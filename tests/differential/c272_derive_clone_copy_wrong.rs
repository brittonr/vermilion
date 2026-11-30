// expect: fail @ 10
use vstd::prelude::*;
verus! {
// A `Copy` derive's automatic `ensures ret == self` is a real impl
// contract; a claim that a field of the clone differs must be rejected.
// (The positive form is c275.)
#[derive(Clone, Copy)]
pub struct Prime { pub a: u64, pub b: bool }
fn wrong(x: &Prime) -> (r: Prime)
    ensures r.a != x.a,
{
    x.clone()
}
}
