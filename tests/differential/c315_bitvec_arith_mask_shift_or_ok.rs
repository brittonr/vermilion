// expect: pass
// Positive parity test for pure kernel-checked `vrml_bitvec_arith`:
// contiguous PTE bitmask extraction, power-of-two low mask, and u16 shift/OR
// roundtrip without bv_decide/Z3.
use vstd::prelude::*;
verus! {

pub proof fn lemma_pte_4k_mask_aligned(pte: u64)
    ensures
        ((pte & 0x0000_ffff_ffff_f000u64) % 4096u64) == 0u64,
        (pte & 0x0000_ffff_ffff_f000u64) < (1u64 << 48u64),
{
    assert(((pte & 0x0000_ffff_ffff_f000u64) % 4096u64) == 0u64) by (bit_vector);
    assert((pte & 0x0000_ffff_ffff_f000u64) < (1u64 << 48u64)) by (bit_vector);
}

pub proof fn lemma_ring_mask_in_bounds(idx: usize)
    ensures
        (idx & 31usize) < 32usize,
{
    assert((idx & 31usize) < 32usize) by (bit_vector);
}

pub proof fn lemma_u16_split_roundtrip(v: u16)
    ensures
        (((v & 0xffu16) as u8) as u16) | ((((v >> 8u16) as u8) as u16) << 8u16) == v,
{
    assert((((v & 0xffu16) as u8) as u16) | ((((v >> 8u16) as u8) as u16) << 8u16) == v)
        by (bit_vector);
}

} // verus!
