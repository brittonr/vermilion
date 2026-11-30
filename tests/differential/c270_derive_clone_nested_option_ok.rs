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
}
