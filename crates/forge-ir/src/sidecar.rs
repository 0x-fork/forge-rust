//! Lossless storage for large whole-program IR bodies. The header and symbol
//! names stay readable without inflating the body (including on cache hits).

use std::io::{self, Write};

const TAG: &[u8] = b"\xffLZ4";
// LZ4 blocks have an external size. Bound each allocation made from disk
// data. Larger modules can always use the original text representation.
const MAX_BODY: usize = 64 << 20;
const MIN_BODY: usize = 16 << 10;
const CHUNKED: &[u8] = b"\xffLZB";
const CHUNK: usize = 1 << 20;
const MAX_CHUNKED: usize = 256 << 20;

fn write_chunks(out: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    out.write_all(CHUNKED)?;
    out.write_all(&(bytes.len() as u32).to_le_bytes())?;
    let mut buffer = vec![0; lz4_flex::block::get_maximum_output_size(CHUNK)];
    for chunk in bytes.chunks(CHUNK) {
        let len = lz4_flex::block::compress_into(chunk, &mut buffer).map_err(io::Error::other)?;
        let payload = if len < chunk.len() { &buffer[..len] } else { chunk };
        out.write_all(&(payload.len() as u32).to_le_bytes())?;
        out.write_all(payload)?;
    }
    Ok(())
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid compressed Forge IR")
}

fn read_size(input: &mut &[u8]) -> io::Result<usize> {
    let (size, rest) = input.split_first_chunk::<4>().ok_or_else(invalid)?;
    *input = rest;
    Ok(u32::from_le_bytes(*size) as usize)
}

fn read_chunks(header: &[u8], mut input: &[u8]) -> io::Result<Vec<u8>> {
    let size = read_size(&mut input)?;
    if size > MAX_CHUNKED || size > input.len().saturating_mul(255) {
        return Err(invalid());
    }
    let mut text = Vec::with_capacity(header.len().checked_add(size).ok_or_else(invalid)?);
    text.extend_from_slice(header);
    let mut remaining = size;
    while remaining > 0 {
        let chunk = remaining.min(CHUNK);
        let packed = read_size(&mut input)?;
        let (block, rest) = input.split_at_checked(packed).ok_or_else(invalid)?;
        input = rest;
        if packed == chunk {
            text.extend_from_slice(block);
        } else {
            if packed > chunk || chunk > packed.saturating_mul(255) {
                return Err(invalid());
            }
            let start = text.len();
            text.resize(start + chunk, 0);
            if lz4_flex::block::decompress_into(block, &mut text[start..]).map_err(|_| invalid())? != chunk {
                return Err(invalid());
            }
        }
        remaining -= chunk;
    }
    if !input.is_empty() {
        return Err(invalid());
    }
    Ok(text)
}

pub fn write_body(out: &mut impl Write, text: &str) -> io::Result<()> {
    if text.len() > MAX_BODY && text.len() <= MAX_CHUNKED {
        return write_chunks(out, text.as_bytes());
    }
    if (MIN_BODY..=MAX_BODY).contains(&text.len()) {
        let block = lz4_flex::block::compress_prepend_size(text.as_bytes());
        if block.len() + TAG.len() < text.len() {
            out.write_all(TAG)?;
            return out.write_all(&block);
        }
    }
    out.write_all(text.as_bytes())
}

/// Return the original header, names and IR for raw text and either LZ4 encoding.
pub fn decode(data: Vec<u8>) -> io::Result<Vec<u8>> {
    // 0xff cannot occur in the original UTF-8 text.
    let Some(i) = data.iter().position(|&b| b == 0xff) else { return Ok(data) };
    if i == 0 || data[i - 1] != b'\n' {
        return Err(invalid());
    }
    if let Some(blocks) = data[i..].strip_prefix(CHUNKED) {
        return read_chunks(&data[..i], blocks);
    }
    let block = data[i..].strip_prefix(TAG).ok_or_else(invalid)?;
    let (size, body) = lz4_flex::block::uncompressed_size(block).map_err(|_| invalid())?;
    if size > MAX_BODY || size > body.len().saturating_mul(255) {
        return Err(invalid());
    }
    let mut text = data[..i].to_vec();
    text.resize(i.checked_add(size).ok_or_else(invalid)?, 0);
    let written = lz4_flex::block::decompress_into(body, &mut text[i..]).map_err(|_| invalid())?;
    if written != size {
        return Err(invalid());
    }
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chunked_bodies_restore_every_byte_and_require_a_complete_stream() {
        let header = b"forge-lto 2 0 0 2\n";
        let mut encoded = header.to_vec();
        // A compressed full chunk and a literal final chunk.
        let mut body = vec![b'x'; CHUNK];
        body.extend_from_slice(b"1234567");
        write_chunks(&mut encoded, &body).unwrap();
        let restored = decode(encoded.clone()).unwrap();
        assert_eq!(&restored[..header.len()], header);
        assert_eq!(&restored[header.len()..], &body);
        for end in [header.len() + 3, header.len() + 7, encoded.len() - 1] {
            assert!(decode(encoded[..end].to_vec()).is_err());
        }
        encoded.push(0);
        assert!(decode(encoded).is_err());
        assert!(decode(b"head\n\xffLZB\xff\xff\xff\xff".to_vec()).is_err());
    }

    #[test]
    fn both_encodings_restore_identical_text() {
        for text in ["func @f".into(), "func @f\n".repeat(8192)] {
            let mut bytes = b"forge-lto 2 1 0 2\nname\n".to_vec();
            let mut expected = bytes.clone();
            expected.extend(text.as_bytes());
            write_body(&mut bytes, &text).unwrap();
            if text.len() >= MIN_BODY {
                assert!(bytes.len() < expected.len() / 2);
                assert!(decode(bytes[..bytes.len() / 2].to_vec()).is_err());
            }
            assert_eq!(decode(bytes).unwrap(), expected);
        }
        assert!(decode(b"header\n\xffLZ4\xff\xff\xff\xffx".to_vec()).is_err());
    }
}
