// expect: pass
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full }
// The reduced failing form of c266: the same two `&mut` parameters and the
// same postcondition, but the `Option` residual goes through `?` with a
// datatype error. Verus moves that residual under a variant guard
// (`assume tmp is Break ==> has_resolved(tmp->Break_0)`), places the
// `Continue` payload's binding in the arm that falls through, and states a
// passed-through error's identity through vstd's `spec_from` at equal Rust
// types. c266 lowers at the pin; this one is refused until the guarded
// owned marker is dropped, the one-sided binding is made visible after the
// join, and `spec_from::<E, E>` carries its identity.
fn step(s: &mut S, effects: &mut Vec<u64>, x: Option<u64>) -> (r: Result<(), E>)
    ensures
        r is Err ==> final(s).n == old(s).n && final(effects)@ == old(effects)@,
        r is Err ==> r == Err::<(), E>(E::Full),
        r is Ok ==> final(s).n == old(s).n + 1 && final(effects)@ == old(effects)@.push(old(s).n),
{
    if s.n == u64::MAX {
        return Err(E::Full);
    }
    let v = x.ok_or(E::Full)?;
    // Read the `Continue` payload after the `?` join; the guard keeps the
    // variant access syntactically under `x is Some`, as c252's clause does.
    assert(x is Some ==> v == x->Some_0);
    effects.push(s.n);
    s.n = s.n + 1;
    Ok(())
}
}
