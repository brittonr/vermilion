// expect: fail @ 9
// Fail-closed negative guard for little-endian bit reconstruction:
// wrong byte weight `255` instead of `256` must be rejected by both verifiers.
use vstd::prelude::*;
verus! {

proof fn lemma_u32_le_bits_wrong(b0: u8, b1: u8)
    ensures
        ((b0 as u32) | ((b1 as u32) << 8u32)) as int
            == (b0 as int) + (b1 as int) * 255,
{
}

} // verus!
