// expect: pass
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full }
// The recorded starter: two `&mut` parameters, an unguarded (Copy) `Option`
// residual through `let ... else`, a max guard returning `Err`, then a push
// and an increment. No `has_resolved` marker is emitted for the Copy
// payload, so this lowers at the pin and separates the resolution/join
// failure from the sequential fragment itself.
fn step(s: &mut S, effects: &mut Vec<u64>, x: Option<u64>) -> (r: Result<(), E>)
    ensures
        r is Err ==> final(s).n == old(s).n && final(effects)@ == old(effects)@,
        r is Ok ==> final(s).n == old(s).n + 1 && final(effects)@ == old(effects)@.push(old(s).n),
{
    if s.n == u64::MAX {
        return Err(E::Full);
    }
    let Some(_v) = x else {
        return Err(E::Full);
    };
    effects.push(s.n);
    s.n = s.n + 1;
    Ok(())
}
}
