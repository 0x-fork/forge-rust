//! Lossless storage for large whole-program IR bodies. The header and symbol
//! names stay readable without inflating the body (including on cache hits).

use std::io::{self, Write};

const TAG: &[u8] = b"\xffLZ4";
// LZ4 blocks have an external size. Bound each allocation made from disk
// data. Larger modules can always use the original text representation.
const MAX_BODY: usize = 64 << 20;
const MIN_BODY: usize = 16 << 10;

pub fn write_body(out: &mut impl Write, text: &str) -> io::Result<()> {
    if (MIN_BODY..=MAX_BODY).contains(&text.len()) {
        let block = lz4_flex::block::compress_prepend_size(text.as_bytes());
        if block.len() + TAG.len() < text.len() {
            out.write_all(TAG)?;
            return out.write_all(&block);
        }
    }
    out.write_all(text.as_bytes())
}

/// Return the original header, names and IR for both on-disk encodings.
pub fn decode(data: Vec<u8>) -> io::Result<Vec<u8>> {
    // 0xff cannot occur in the original UTF-8 text.
    let Some(i) = data.iter().position(|&b| b == 0xff) else { return Ok(data) };
    let bad = || io::Error::new(io::ErrorKind::InvalidData, "invalid compressed Forge IR");
    let block = data[i..].strip_prefix(TAG).ok_or_else(bad)?;
    let (size, body) = lz4_flex::block::uncompressed_size(block).map_err(|_| bad())?;
    if i == 0 || data[i - 1] != b'\n' || size > MAX_BODY || size > body.len().saturating_mul(255) {
        return Err(bad());
    }
    let mut text = data[..i].to_vec();
    text.resize(i.checked_add(size).ok_or_else(bad)?, 0);
    let written = lz4_flex::block::decompress_into(body, &mut text[i..]).map_err(|_| bad())?;
    if written != size {
        return Err(bad());
    }
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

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
