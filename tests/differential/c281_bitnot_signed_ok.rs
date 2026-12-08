// expect: pass
// Signed bitwise complement (`BitNot(None)`) equals `-x - 1` across `i32`/`i64`.
use vstd::prelude::*;
verus! {
fn bitnot_i32(x: i32) -> (r: i32)
    ensures
        r as int == -(x as int) - 1,
{
    let r = !x;
    assert((!x) == sub(-1i32, x)) by (bit_vector);
    r
}

fn bitnot_i64(x: i64) -> (r: i64)
    ensures
        r as int == -(x as int) - 1,
{
    let r = !x;
    assert((!x) == sub(-1i64, x)) by (bit_vector);
    r
}
} // verus!
