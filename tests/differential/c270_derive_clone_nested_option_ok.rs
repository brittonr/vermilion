// expect: pass
use vstd::prelude::*;
verus! {
// The reported shape: a derived `Clone` over a struct with an `Option`
// field, nested in a derived enum. The derive lowers to field clones;
// `Option<T>::clone`'s vstd contract speaks through `cloned`.
#[derive(Clone)]
pub struct In { pub a: u64, pub b: Option<u64> }
#[derive(Clone)]
pub enum Ev { One(In), Two }
fn dup(x: &Ev) -> (r: Ev) {
    x.clone()
}
// A genuine caller obligation (the derive itself has no ensures): cloning
// a borrow leaves its referent readable. Its postcondition is the
// source-mapped obligation the differential harness needs for this case.
fn keep(x: &In) -> (a: u64)
    ensures a == x.a,
{
    let copy = x.clone();
    x.a
}
}
