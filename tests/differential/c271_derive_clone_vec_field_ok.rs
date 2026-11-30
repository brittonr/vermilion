// expect: pass
use vstd::prelude::*;
verus! {
// A derived `Clone` over a `Vec<u64>` field: the derive calls
// `Vec<u64>::clone`, whose vstd contract is the pointwise `cloned::<u64>`
// plus the length equation.
#[derive(Clone)]
pub struct Bucket { pub xs: Vec<u64>, pub tag: u64 }
fn count(b: &Bucket) -> (n: usize)
    ensures n == b.xs@.len(),
{
    let copy = b.clone();
    b.xs.len()
}
}
