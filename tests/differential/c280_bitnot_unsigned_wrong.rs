// expect: fail @ 8
// Fail-closed negative guard for unsigned bitwise NOT: `!x` is `(2^32 - 1) - x`,
// NOT equal to `x`. Both Verus and Lean must reject this postcondition.
use vstd::prelude::*;
verus! {
fn bad_bitnot_u32(x: u32) -> (r: u32)
    requires x == 0u32,
    ensures r == 0u32,
{
    !x
}
} // verus!
