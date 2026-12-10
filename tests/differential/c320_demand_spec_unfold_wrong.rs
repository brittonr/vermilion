// expect: fail @ 35
// Fail-closed negative control paired with c319: an unrevealed `opaque` spec
// cannot be unfolded even under demand-driven unfolding, and an off-by-one
// arithmetic postcondition must fail closed at the exact same span as Verus.
use vstd::prelude::*;
verus! {

#[verifier::opaque]
pub open spec fn opaque_aligned(x: int) -> bool {
    x % 4096 == 0
}

pub open spec fn leaf_offset(x: int) -> int {
    x + 4096
}

pub open spec fn mid_aligned(x: int) -> bool {
    leaf_offset(x) % 4096 == 0
}

pub open spec fn top_valid_addr(x: int) -> bool {
    0 <= x && x < 0x1000_0000 && mid_aligned(x)
}

pub open spec fn unrelated_heavy_a(s: Seq<u8>) -> bool {
    s.len() >= 64 && forall|i: int| 0 <= i < s.len() ==> (s[i] as int) < 256
}

pub fn check_opaque_stays_hidden(s: &[u8], x: u64) -> (out: u64)
    requires
        unrelated_heavy_a(s@),
        x < 0x1000_0000u64,
        opaque_aligned(x as int),
    ensures
        top_valid_addr(out as int),
{
    x
}

} // verus!
