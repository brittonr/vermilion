// expect: fail @ 31
// Fail-closed negative control paired with c309: wrong postcondition on
// `MAX_ALIGNED_BYTES` + recursive `spec fn` over `u16` must be rejected by
// both Verus and Lean at the same line.
use vstd::prelude::*;
verus! {

pub const BLOCK_SIZE: u64 = 4096;
pub const MAX_ALIGNED_BYTES: u64 = (u64::MAX / BLOCK_SIZE) * BLOCK_SIZE;

pub open spec fn count_matching(xs: Seq<u16>, target: u16) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0nat
    } else {
        count_matching(xs.drop_last(), target)
            + if xs.last() == target { 1nat } else { 0nat }
    }
}

pub fn check_aligned_limit(n: u64, tag: u16) -> (res: bool)
    ensures
        res <==> n <= MAX_ALIGNED_BYTES && tag < 100u16,
{
    n <= MAX_ALIGNED_BYTES && tag < 100u16
}

pub proof fn lemma_count_empty_wrong(target: u16)
    ensures
        count_matching(Seq::<u16>::empty(), target) == 1nat,
{
}

} // verus!
