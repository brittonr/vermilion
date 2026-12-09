// expect: pass
// Positive parity test for pure kernel-checked `vrml_bitvec_bitwise`:
// bit-subset transitivity and mask attenuation over u32 without bv_decide/Z3.
use vstd::prelude::*;
verus! {

pub proof fn lemma_subset_transitive(a: u32, b: u32, c: u32)
    requires
        (a & !b) == 0u32,
        (b & !c) == 0u32,
    ensures
        (a & !c) == 0u32,
{
    assert(((a & !b) == 0u32 && (b & !c) == 0u32) ==> (a & !c) == 0u32) by (bit_vector);
}

pub proof fn lemma_attenuate_subset(rights: u32, mask: u32)
    ensures
        ((rights & mask) & !rights) == 0u32,
        ((rights & mask) & !mask) == 0u32,
{
    assert(((rights & mask) & !rights) == 0u32) by (bit_vector);
    assert(((rights & mask) & !mask) == 0u32) by (bit_vector);
}

} // verus!
