// expect: fail @ 11
// Fail-closed negative control paired with c315: 4 KiB PTE mask is NOT
// guaranteed to be 8 KiB aligned; both Verus and Lean must reject it.
use vstd::prelude::*;
verus! {

pub proof fn lemma_pte_4k_mask_8k_wrong(pte: u64)
    ensures
        ((pte & 0x0000_ffff_ffff_f000u64) % 8192u64) == 0u64,
{
    assert(((pte & 0x0000_ffff_ffff_f000u64) % 8192u64) == 0u64) by (bit_vector);
}

} // verus!
