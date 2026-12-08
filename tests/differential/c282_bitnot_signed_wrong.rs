// expect: fail @ 8
// Fail-closed negative guard for signed bitwise NOT: `!x` is `-x - 1`, NOT `-x`.
use vstd::prelude::*;
verus! {
fn bad_bitnot_i32(x: i32) -> (r: i32)
    requires x > i32::MIN,
    ensures r as int == -(x as int),
{
    !x
}
} // verus!
