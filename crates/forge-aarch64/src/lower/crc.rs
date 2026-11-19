//! Select CRC32B for eight unrolled reflected polynomial steps.
use super::*;

impl Lower<'_> {
    fn crc_binary(&self, v: Value, op: BinaryOp) -> Option<[Value; 2]> {
        match self.f.value_inst_data(v)? {
            InstData::Binary { op: actual, args } if *actual == op => Some(*args),
            _ => None,
        }
    }

    fn crc_mask(&self, v: Value) -> Option<(Value, u64)> {
        let [a, b] = self.crc_binary(v, BinaryOp::Band)?;
        self.iconst(b)
            .map(|k| (a, k))
            .or_else(|| self.iconst(a).map(|k| (b, k)))
    }

    /// Recover the input to eight iterations of
    /// (s >> 1) ^ (poly & -(s & 1)).
    fn crc_byte_input(&self, mut xor: [Value; 2]) -> Option<(Value, AluOp)> {
        let mut polynomial = None;
        let mut required_shift = None;
        for step in 0..8 {
            let (shift, mask) = if self.crc_binary(xor[0], BinaryOp::Ushr).is_some() {
                (xor[0], xor[1])
            } else {
                (xor[1], xor[0])
            };
            if required_shift.is_some_and(|v| v != shift) {
                return None;
            }
            let [state, amount] = self.crc_binary(shift, BinaryOp::Ushr)?;
            let (neg, poly) = self.crc_mask(mask)?;
            if self.iconst(amount) != Some(1) || polynomial.is_some_and(|p| p != poly) {
                return None;
            }
            let op = match poly {
                0xedb8_8320 => AluOp::Crc32b,
                0x82f6_3b78 => AluOp::Crc32cb,
                _ => return None,
            };
            polynomial = Some(poly);
            let InstData::Unary {
                op: UnaryOp::Ineg,
                arg,
                ..
            } = *self.f.value_inst_data(neg)?
            else {
                return None;
            };
            let (bit_source, 1) = self.crc_mask(arg)? else {
                return None;
            };
            // Both polynomials are even. Simplification can read bit zero
            // directly from the preceding shift, bypassing its XOR.
            required_shift = (bit_source != state).then_some(bit_source);
            if step == 7 {
                return required_shift.is_none().then_some((state, op));
            }
            xor = self.crc_binary(state, BinaryOp::Bxor)?;
        }
        None
    }

    pub(super) fn lower_crc_byte(&mut self, rd: Reg, a: Value, b: Value) -> bool {
        let Some((state, op)) = self.crc_byte_input([a, b]) else {
            return false;
        };
        // CRC of a zero byte advances the accumulator by eight bits. The
        // accumulator already includes the input byte XOR, if any.
        self.c.uses[self.f.resolve(state).index()] += 1;
        self.consume(a);
        self.consume(b);
        let rn = self.reg(state);
        self.emit(MInst::AluRRR {
            op,
            sz: Size::W,
            rd,
            rn,
            rm: zr(),
        });
        true
    }
}
