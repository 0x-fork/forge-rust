//! Instruction encoders (pure functions of hardware register numbers and
//! immediates) and immediate-encodability helpers.

use crate::inst::*;

// ------------------------------------------------------------ immediates

/// `add/sub` immediate: 12 bits, optionally shifted left by 12.
#[inline]
pub fn imm12(v: u64) -> Option<(u16, bool)> {
    if v < 0x1000 {
        Some((v as u16, false))
    } else if v & 0xfff == 0 && v >> 12 < 0x1000 {
        Some(((v >> 12) as u16, true))
    } else {
        None
    }
}

#[inline]
fn is_shifted_mask(v: u64) -> bool {
    v != 0 && ((v | (v - 1)).wrapping_add(1) & (v | (v - 1))) == 0
}

/// Logical (bitmask) immediate encoding `N:immr:imms` for a register of
/// `reg_bits` (32 or 64). `imm` must fit in `reg_bits`.
pub fn logical_imm(imm: u64, reg_bits: u32) -> Option<u16> {
    let imm = if reg_bits == 32 { imm & 0xffff_ffff } else { imm };
    if imm == 0 || imm == u64::MAX || (reg_bits == 32 && imm == 0xffff_ffff) {
        return None;
    }
    let mut size = reg_bits;
    loop {
        size /= 2;
        let mask = (1u64 << size) - 1;
        if (imm & mask) != ((imm >> size) & mask) {
            size *= 2;
            break;
        }
        if size <= 2 {
            break;
        }
    }
    let mask = u64::MAX >> (64 - size);
    let mut imm = imm & mask;
    let (i, cto);
    if is_shifted_mask(imm) {
        i = imm.trailing_zeros();
        cto = (imm >> i).trailing_ones();
    } else {
        imm |= !mask;
        if !is_shifted_mask(!imm) {
            return None;
        }
        let clo = imm.leading_ones();
        i = 64 - clo;
        cto = clo + imm.trailing_ones() - (64 - size);
    }
    let immr = (size - i) & (size - 1);
    let mut nimms = (!(size - 1)) << 1;
    nimms |= cto - 1;
    let n = ((nimms >> 6) & 1) ^ 1;
    Some(((n << 12) | (immr << 6) | (nimms & 0x3f)) as u16)
}

/// The 8-bit `fmov` immediate for `bits` (raw IEEE), if representable.
pub fn fp_imm8(bits: u64, sz: FSize) -> Option<u8> {
    match sz {
        FSize::D => {
            if bits & 0xffff_ffff_ffff != 0 {
                return None;
            }
            let a = (bits >> 63) & 1;
            let b = (bits >> 62) & 1;
            let rep = (bits >> 54) & 0xff;
            let cdefgh = (bits >> 48) & 0x3f;
            let want = if b == 1 { 0 } else { 0xff };
            if rep != want {
                return None;
            }
            Some(((a << 7) | ((1 - b) << 6) | cdefgh) as u8)
        }
        FSize::S => {
            let bits = bits & 0xffff_ffff;
            if bits & 0x7ffff != 0 {
                return None;
            }
            let a = (bits >> 31) & 1;
            let b = (bits >> 30) & 1;
            let rep = (bits >> 25) & 0x1f;
            let cdefgh = (bits >> 19) & 0x3f;
            let want = if b == 1 { 0 } else { 0x1f };
            if rep != want {
                return None;
            }
            Some(((a << 7) | ((1 - b) << 6) | cdefgh) as u8)
        }
    }
}

/// Instructions needed by [`materialize_const`].
pub fn const_cost(value: u64, sz: Size) -> u32 {
    let mut n = 0;
    materialize_const(0, value, sz, |_| n += 1);
    n
}

/// Emits the shortest movz/movn/movk (or orr #imm) sequence for `value`.
pub fn materialize_const(rd: u32, value: u64, sz: Size, mut emit: impl FnMut(u32)) {
    let (value, halves) = match sz {
        Size::W => (value & 0xffff_ffff, 2u32),
        Size::X => (value, 4u32),
    };
    let hw = |i: u32| ((value >> (16 * i)) & 0xffff) as u32;
    let zeros = (0..halves).filter(|&i| hw(i) == 0).count() as u32;
    let ones = (0..halves).filter(|&i| hw(i) == 0xffff).count() as u32;
    let use_movn = ones > zeros;
    let fill = if use_movn { 0xffff } else { 0 };
    let needed = (0..halves).filter(|&i| hw(i) != fill).count() as u32;
    if needed > 1
        && let Some(bits) = logical_imm(value, sz.bits())
    {
        emit(enc_logic_imm(AluOp::Orr, sz, rd, 31, bits));
        return;
    }
    if needed == 0 {
        emit(enc_movwide(if use_movn { 0 } else { 2 }, sz, rd, 0, 0));
        return;
    }
    let mut first = true;
    for i in 0..halves {
        let h = hw(i);
        if h == fill {
            continue;
        }
        if first {
            if use_movn {
                emit(enc_movwide(0, sz, rd, (!h) & 0xffff, i));
            } else {
                emit(enc_movwide(2, sz, rd, h, i));
            }
            first = false;
        } else {
            emit(enc_movwide(3, sz, rd, h, i));
        }
    }
}

// ------------------------------------------------------------- encoders

#[inline]
pub fn enc_movwide(opc: u32, sz: Size, rd: u32, imm16: u32, hw: u32) -> u32 {
    // opc: 0 = movn, 2 = movz, 3 = movk
    (sz.sf() << 31) | (opc << 29) | 0x1280_0000 | (hw << 21) | (imm16 << 5) | rd
}

fn alu_base(op: AluOp) -> (u32, u32) {
    // (opc:S bits for add/sub family at 30..29, or logical opc/N)
    match op {
        AluOp::Add => (0b00, 0),
        AluOp::Adds => (0b01, 0),
        AluOp::Sub => (0b10, 0),
        AluOp::Subs => (0b11, 0),
        AluOp::And => (0b00, 0),
        AluOp::Bic => (0b00, 1),
        AluOp::Orr => (0b01, 0),
        AluOp::Orn => (0b01, 1),
        AluOp::Eor => (0b10, 0),
        AluOp::Eon => (0b10, 1),
        AluOp::Ands => (0b11, 0),
        _ => unreachable!("{op:?}"),
    }
}

#[inline]
fn is_addsub(op: AluOp) -> bool {
    matches!(op, AluOp::Add | AluOp::Sub | AluOp::Adds | AluOp::Subs)
}

pub fn enc_alu_rrr(op: AluOp, sz: Size, rd: u32, rn: u32, rm: u32) -> u32 {
    let sf = sz.sf() << 31;
    let dp2 = |opcode: u32| sf | 0x1AC0_0000 | (rm << 16) | (opcode << 10) | (rn << 5) | rd;
    match op {
        AluOp::Udiv => dp2(0b000010),
        AluOp::Sdiv => dp2(0b000011),
        AluOp::Lslv => dp2(0b001000),
        AluOp::Lsrv => dp2(0b001001),
        AluOp::Asrv => dp2(0b001010),
        AluOp::Rorv => dp2(0b001011),
        AluOp::Smulh => 0x9B40_7C00 | (rm << 16) | (rn << 5) | rd,
        AluOp::Umulh => 0x9BC0_7C00 | (rm << 16) | (rn << 5) | rd,
        _ => enc_alu_rrr_shift(op, sz, rd, rn, rm, ShiftOp::Lsl, 0),
    }
}

pub fn enc_alu_rrr_shift(op: AluOp, sz: Size, rd: u32, rn: u32, rm: u32, shift: ShiftOp, amt: u8) -> u32 {
    let (opc, n) = alu_base(op);
    let sf = sz.sf() << 31;
    let base = if is_addsub(op) { 0x0B00_0000 } else { 0x0A00_0000 };
    sf | (opc << 29) | base | ((shift as u32) << 22) | (n << 21) | (rm << 16) | ((amt as u32) << 10) | (rn << 5) | rd
}

pub fn enc_alu_rrr_ext(op: AluOp, sz: Size, rd: u32, rn: u32, rm: u32, ext: ExtOp, amt: u8) -> u32 {
    let (opc, _) = alu_base(op);
    debug_assert!(is_addsub(op));
    (sz.sf() << 31) | (opc << 29) | 0x0B20_0000 | (rm << 16) | ((ext as u32) << 13) | ((amt as u32) << 10) | (rn << 5) | rd
}

pub fn enc_alu_imm12(op: AluOp, sz: Size, rd: u32, rn: u32, imm: u16, lsl12: bool) -> u32 {
    let (opc, _) = alu_base(op);
    debug_assert!(is_addsub(op));
    (sz.sf() << 31) | (opc << 29) | 0x1100_0000 | ((lsl12 as u32) << 22) | ((imm as u32) << 10) | (rn << 5) | rd
}

pub fn enc_logic_imm(op: AluOp, sz: Size, rd: u32, rn: u32, bits: u16) -> u32 {
    let (opc, n) = alu_base(op);
    debug_assert!(n == 0 && !is_addsub(op));
    (sz.sf() << 31) | (opc << 29) | 0x1200_0000 | ((bits as u32) << 10) | (rn << 5) | rd
}

pub fn enc_alu3(op: Alu3Op, sz: Size, rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
    let base = match op {
        Alu3Op::Madd => 0x1B00_0000 | (sz.sf() << 31),
        Alu3Op::Msub => 0x1B00_8000 | (sz.sf() << 31),
        Alu3Op::Smaddl => 0x9B20_0000,
        Alu3Op::Umaddl => 0x9BA0_0000,
    };
    base | (rm << 16) | (ra << 10) | (rn << 5) | rd
}

pub fn enc_bit(op: BitOp, sz: Size, rd: u32, rn: u32) -> u32 {
    let opcode = match (op, sz) {
        (BitOp::Rbit, _) => 0,
        (BitOp::Rev16, _) => 1,
        (BitOp::Rev32, _) => 2,
        (BitOp::Rev, Size::W) => 2,
        (BitOp::Rev, Size::X) => 3,
        (BitOp::Clz, _) => 4,
        (BitOp::Cls, _) => 5,
    };
    (sz.sf() << 31) | 0x5AC0_0000 | (opcode << 10) | (rn << 5) | rd
}

pub fn enc_bfm(signed: bool, sz: Size, rd: u32, rn: u32, immr: u8, imms: u8) -> u32 {
    let opc = if signed { 0 } else { 2 };
    (sz.sf() << 31) | (opc << 29) | 0x1300_0000 | (sz.sf() << 22) | ((immr as u32) << 16) | ((imms as u32) << 10) | (rn << 5) | rd
}

pub fn enc_extr(sz: Size, rd: u32, rn: u32, rm: u32, lsb: u8) -> u32 {
    (sz.sf() << 31) | 0x1380_0000 | (sz.sf() << 22) | (rm << 16) | ((lsb as u32) << 10) | (rn << 5) | rd
}

pub fn enc_csel(op: CselOp, sz: Size, cond: Cond, rd: u32, rn: u32, rm: u32) -> u32 {
    let (o, o2) = match op {
        CselOp::Csel => (0, 0),
        CselOp::Csinc => (0, 1),
        CselOp::Csinv => (1, 0),
        CselOp::Csneg => (1, 1),
    };
    (sz.sf() << 31) | (o << 30) | 0x1A80_0000 | (rm << 16) | ((cond as u32) << 12) | (o2 << 10) | (rn << 5) | rd
}

pub fn enc_ccmp(sz: Size, rn: u32, rm: u32, nzcv: u8, cond: Cond) -> u32 {
    (sz.sf() << 31) | 0x7A40_0000 | (rm << 16) | ((cond as u32) << 12) | (rn << 5) | nzcv as u32
}

/// Load/store opcode bits for the unsigned-offset form (`size:V:opc` at
/// 31..22 including the fixed 111x01 pattern).
pub fn ldst_base_load(op: LoadOp) -> u32 {
    match op {
        LoadOp::U8 => 0x3940_0000,
        LoadOp::S8X => 0x3980_0000,
        LoadOp::S8W => 0x39C0_0000,
        LoadOp::U16 => 0x7940_0000,
        LoadOp::S16X => 0x7980_0000,
        LoadOp::S16W => 0x79C0_0000,
        LoadOp::U32 => 0xB940_0000,
        LoadOp::S32 => 0xB980_0000,
        LoadOp::X64 => 0xF940_0000,
        LoadOp::F32 => 0xBD40_0000,
        LoadOp::F64 => 0xFD40_0000,
        LoadOp::Q128 => 0x3DC0_0000,
    }
}
pub fn ldst_base_store(op: StoreOp) -> u32 {
    match op {
        StoreOp::B8 => 0x3900_0000,
        StoreOp::H16 => 0x7900_0000,
        StoreOp::W32 => 0xB900_0000,
        StoreOp::X64 => 0xF900_0000,
        StoreOp::F32 => 0xBD00_0000,
        StoreOp::F64 => 0xFD00_0000,
        StoreOp::Q128 => 0x3D80_0000,
    }
}

/// `[rn, #imm12 * size]`
#[inline]
pub fn enc_ldst_uimm(base: u32, rt: u32, rn: u32, imm12: u32) -> u32 {
    base | (imm12 << 10) | (rn << 5) | rt
}
/// `[rn, #simm9]` (ldur/stur)
#[inline]
pub fn enc_ldst_simm9(base: u32, rt: u32, rn: u32, simm9: i32) -> u32 {
    (base & !0x0100_0000) | (((simm9 as u32) & 0x1ff) << 12) | (rn << 5) | rt
}
/// `[rn, rm, {lsl|uxtw|sxtw|sxtx} {#s}]`; option: 2 = uxtw, 3 = lsl, 6 = sxtw, 7 = sxtx
#[inline]
pub fn enc_ldst_reg(base: u32, rt: u32, rn: u32, rm: u32, option: u32, s: bool) -> u32 {
    (base & !0x0100_0000) | 0x0020_0800 | (rm << 16) | (option << 13) | ((s as u32) << 12) | (rn << 5) | rt
}

/// ldp/stp, 64-bit GPR or D registers. `mode`: 1 = post-index, 2 = signed offset, 3 = pre-index.
pub fn enc_ldp_stp(load: bool, fp: bool, mode: u32, rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    let opc = if fp { 0b01 } else { 0b10 };
    let v = fp as u32;
    let imm7 = ((off / 8) as u32) & 0x7f;
    (opc << 30) | (0b101 << 27) | (v << 26) | (mode << 23) | ((load as u32) << 22) | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt
}

/// ldp/stp of q registers (signed offset), used by inline memcpy.
pub fn enc_ldp_stp_q(load: bool, rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    let imm7 = ((off / 16) as u32) & 0x7f;
    (0b10 << 30) | (0b101 << 27) | (1 << 26) | (2 << 23) | ((load as u32) << 22) | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt
}

pub fn enc_fpu_rr(op: FpuOp1, sz: FSize, rd: u32, rn: u32) -> u32 {
    let opcode = match op {
        FpuOp1::Abs => 0b000001,
        FpuOp1::Neg => 0b000010,
        FpuOp1::Sqrt => 0b000011,
        FpuOp1::Cvt => match sz {
            FSize::S => 0b000101, // to double
            FSize::D => 0b000100, // to single
        },
        FpuOp1::RintN => 0b001000,
        FpuOp1::RintP => 0b001001,
        FpuOp1::RintM => 0b001010,
        FpuOp1::RintZ => 0b001011,
        FpuOp1::RintA => 0b001100,
    };
    0x1E20_4000 | (sz.ftype() << 22) | (opcode << 15) | (rn << 5) | rd
}

pub fn enc_fmov_rr(rd: u32, rn: u32) -> u32 {
    0x1E60_4000 | (rn << 5) | rd
}

/// mov vd.16b, vn.16b (orr vd.16b, vn.16b, vn.16b)
pub fn enc_vmov16b(rd: u32, rn: u32) -> u32 {
    0x4EA0_1C00 | (rn << 16) | (rn << 5) | rd
}

/// mov xd, vn.d[1] (umov)
pub fn enc_umov_d1(rd: u32, rn: u32) -> u32 {
    0x4E18_3C00 | (rn << 5) | rd
}

/// mov vd.d[1], xn (ins, general register)
pub fn enc_ins_d1(rd: u32, rn: u32) -> u32 {
    0x4E18_1C00 | (rn << 5) | rd
}

pub fn enc_fpu_rrr(op: FpuOp2, sz: FSize, rd: u32, rn: u32, rm: u32) -> u32 {
    let opcode = match op {
        FpuOp2::Mul => 0,
        FpuOp2::Div => 1,
        FpuOp2::Add => 2,
        FpuOp2::Sub => 3,
        FpuOp2::Max => 4,
        FpuOp2::Min => 5,
        FpuOp2::MaxNm => 6,
        FpuOp2::MinNm => 7,
    };
    0x1E20_0800 | (sz.ftype() << 22) | (rm << 16) | (opcode << 12) | (rn << 5) | rd
}

pub fn enc_fcmp(sz: FSize, rn: u32, rm: u32) -> u32 {
    0x1E20_2000 | (sz.ftype() << 22) | (rm << 16) | (rn << 5)
}

pub fn enc_fcsel(sz: FSize, cond: Cond, rd: u32, rn: u32, rm: u32) -> u32 {
    0x1E20_0C00 | (sz.ftype() << 22) | (rm << 16) | ((cond as u32) << 12) | (rn << 5) | rd
}

pub fn enc_fmov_imm(sz: FSize, rd: u32, imm8: u8) -> u32 {
    0x1E20_1000 | (sz.ftype() << 22) | ((imm8 as u32) << 13) | rd
}

/// movi dd, #0
pub fn enc_movi_zero(rd: u32) -> u32 {
    0x2F00_E400 | rd
}

/// fmov s/d <- w/x
pub fn enc_mov_to_fpu(sz: FSize, rd: u32, rn: u32) -> u32 {
    match sz {
        FSize::S => 0x1E27_0000 | (rn << 5) | rd,
        FSize::D => 0x9E67_0000 | (rn << 5) | rd,
    }
}
/// fmov w/x <- s/d
pub fn enc_mov_from_fpu(sz: FSize, rd: u32, rn: u32) -> u32 {
    match sz {
        FSize::S => 0x1E26_0000 | (rn << 5) | rd,
        FSize::D => 0x9E66_0000 | (rn << 5) | rd,
    }
}

pub fn enc_int_to_fpu(signed: bool, isz: Size, fsz: FSize, rd: u32, rn: u32) -> u32 {
    let base = if signed { 0x1E22_0000 } else { 0x1E23_0000 };
    base | (isz.sf() << 31) | (fsz.ftype() << 22) | (rn << 5) | rd
}

pub fn enc_fpu_to_int(signed: bool, isz: Size, fsz: FSize, rd: u32, rn: u32) -> u32 {
    let base = if signed { 0x1E38_0000 } else { 0x1E39_0000 };
    base | (isz.sf() << 31) | (fsz.ftype() << 22) | (rn << 5) | rd
}

pub fn enc_cnt8b(rd: u32, rn: u32) -> u32 {
    0x0E20_5800 | (rn << 5) | rd
}
pub fn enc_addv8b(rd: u32, rn: u32) -> u32 {
    0x0E31_B800 | (rn << 5) | rd
}
/// bsl vd.8b, vn.8b, vm.8b
pub fn enc_bsl8b(rd: u32, rn: u32, rm: u32) -> u32 {
    0x2E60_1C00 | (rm << 16) | (rn << 5) | rd
}

pub fn enc_lse(op: AtomicOp, size: u8, ord: Ordering, rs: u32, rt: u32, rn: u32) -> u32 {
    let (o3, opc) = match op {
        AtomicOp::Add => (0, 0),
        AtomicOp::Clr => (0, 1),
        AtomicOp::Eor => (0, 2),
        AtomicOp::Set => (0, 3),
        AtomicOp::Smax => (0, 4),
        AtomicOp::Smin => (0, 5),
        AtomicOp::Umax => (0, 6),
        AtomicOp::Umin => (0, 7),
        AtomicOp::Swp => (1, 0),
    };
    0x3820_0000
        | ((size as u32) << 30)
        | ((ord.acquire as u32) << 23)
        | ((ord.release as u32) << 22)
        | (rs << 16)
        | (o3 << 15)
        | (opc << 12)
        | (rn << 5)
        | rt
}

pub fn enc_cas(size: u8, ord: Ordering, rs: u32, rt: u32, rn: u32) -> u32 {
    0x08A0_7C00 | ((size as u32) << 30) | ((ord.acquire as u32) << 22) | (rs << 16) | ((ord.release as u32) << 15) | (rn << 5) | rt
}

pub fn enc_ldar(size: u8, rt: u32, rn: u32) -> u32 {
    0x08DF_FC00 | ((size as u32) << 30) | (rn << 5) | rt
}
pub fn enc_stlr(size: u8, rt: u32, rn: u32) -> u32 {
    0x089F_FC00 | ((size as u32) << 30) | (rn << 5) | rt
}

pub const DMB_ISH: u32 = 0xD503_3BBF;
pub const DMB_ISHLD: u32 = 0xD503_39BF;
pub const RET: u32 = 0xD65F_03C0;
pub const NOP: u32 = 0xD503_201F;

pub fn enc_brk(imm: u16) -> u32 {
    0xD420_0000 | ((imm as u32) << 5)
}
pub fn enc_b(off: i64) -> u32 {
    0x1400_0000 | (((off >> 2) as u32) & 0x03ff_ffff)
}
pub fn enc_bl(off: i64) -> u32 {
    0x9400_0000 | (((off >> 2) as u32) & 0x03ff_ffff)
}
pub fn enc_bcond(cond: Cond, off: i64) -> u32 {
    0x5400_0000 | ((((off >> 2) as u32) & 0x7ffff) << 5) | cond as u32
}
pub fn enc_cbz(nz: bool, sz: Size, rt: u32, off: i64) -> u32 {
    0x3400_0000 | (sz.sf() << 31) | ((nz as u32) << 24) | ((((off >> 2) as u32) & 0x7ffff) << 5) | rt
}
pub fn enc_tbz(nz: bool, rt: u32, bit: u8, off: i64) -> u32 {
    let b = bit as u32;
    0x3600_0000 | ((b >> 5) << 31) | ((nz as u32) << 24) | ((b & 31) << 19) | ((((off >> 2) as u32) & 0x3fff) << 5) | rt
}
pub fn enc_br(rn: u32) -> u32 {
    0xD61F_0000 | (rn << 5)
}
pub fn enc_blr(rn: u32) -> u32 {
    0xD63F_0000 | (rn << 5)
}
pub fn enc_adr(rd: u32, off: i64) -> u32 {
    let imm = off as u32;
    0x1000_0000 | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5) | rd
}
pub fn enc_adrp(rd: u32) -> u32 {
    0x9000_0000 | rd
}

/// Patches the branch offset of an already encoded branch word.
pub fn patch_branch(word: u32, off: i64) -> Option<u32> {
    if word & 0x7C00_0000 == 0x1400_0000 {
        // b / bl: imm26
        if !(-(1 << 27)..(1 << 27)).contains(&off) {
            return None;
        }
        return Some((word & 0xFC00_0000) | (((off >> 2) as u32) & 0x03ff_ffff));
    }
    if word & 0xFF00_0010 == 0x5400_0000 || word & 0x7E00_0000 == 0x3400_0000 {
        // b.cond / cbz / cbnz: imm19
        if !(-(1 << 20)..(1 << 20)).contains(&off) {
            return None;
        }
        return Some((word & 0xFF00_001F) | ((((off >> 2) as u32) & 0x7ffff) << 5));
    }
    if word & 0x7E00_0000 == 0x3600_0000 {
        // tbz / tbnz: imm14
        if !(-(1 << 15)..(1 << 15)).contains(&off) {
            return None;
        }
        return Some((word & 0xFFF8_001F) | ((((off >> 2) as u32) & 0x3fff) << 5));
    }
    if word & 0x9F00_0000 == 0x1000_0000 {
        // adr
        if !(-(1 << 20)..(1 << 20)).contains(&off) {
            return None;
        }
        let rd = word & 31;
        return Some(enc_adr(rd, off));
    }
    None
}
