// expect: pass
// Little-endian u64 byte reconstruction via `bor`/`shl` equals the arithmetic
// weighted sum (`vrml_scalar_saturate` reduces `bor_shl_eq_add` before `shl_eq_mul`).
use vstd::prelude::*;
verus! {

proof fn lemma_u64_le_bits_eq_arith(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
)
    ensures
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)) as int
            == (b0 as int)
                + (b1 as int) * 0x100
                + (b2 as int) * 0x1_0000
                + (b3 as int) * 0x100_0000
                + (b4 as int) * 0x1_0000_0000
                + (b5 as int) * 0x100_0000_0000
                + (b6 as int) * 0x1_0000_0000_0000
                + (b7 as int) * 0x100_0000_0000_0000,
{
    assert(
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64))
            == add(
                add(
                    add(
                        add(
                            add(
                                add(
                                    add(b0 as u64, mul(b1 as u64, 0x100u64)),
                                    mul(b2 as u64, 0x1_0000u64),
                                ),
                                mul(b3 as u64, 0x100_0000u64),
                            ),
                            mul(b4 as u64, 0x1_0000_0000u64),
                        ),
                        mul(b5 as u64, 0x100_0000_0000u64),
                    ),
                    mul(b6 as u64, 0x1_0000_0000_0000u64),
                ),
                mul(b7 as u64, 0x100_0000_0000_0000u64),
            )
    ) by (bit_vector);
}

} // verus!
