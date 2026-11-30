// expect: pass
use vstd::prelude::*;
verus! {
// All-primitive fields: Verus's automatic derive for a `Clone` + `Copy`
// type lowers to `*self` and adds `ensures r == self`, so the equality is
// a real impl contract, not a blanket clone-equals-original rule.
#[derive(Clone, Copy)]
pub struct Prime { pub a: u64, pub b: bool }
fn dup(x: &Prime) -> (r: Prime)
    ensures r == *x,
{
    x.clone()
}
fn dup_cloned(x: &Prime) -> (r: Prime)
    ensures cloned(*x, r),
{
    x.clone()
}
// `strictly_cloned` is the raw call_ensures disjunct (no reflexive
// equality). Carrying the same predicate through requires/ensures pins
// that it lowers to one fresh symbol per (item, Rust type arguments).
fn carry(x: &Prime, r: Prime) -> (q: Prime)
    requires vstd::pervasive::strictly_cloned(*x, r),
    ensures vstd::pervasive::strictly_cloned(*x, q),
{
    r
}
}
