// expect: fail @ 14
// Fail-closed negative control paired with c313: reversed bit-subset direction
// must be rejected by both Verus and Lean (zero false acceptances).
use vstd::prelude::*;
verus! {

pub proof fn lemma_subset_reversed_wrong(a: u32, b: u32, c: u32)
    requires
        (a & !b) == 0u32,
        (b & !c) == 0u32,
    ensures
        (c & !a) == 0u32,
{
    assert(((a & !b) == 0u32 && (b & !c) == 0u32) ==> (c & !a) == 0u32) by (bit_vector);
}

} // verus!
