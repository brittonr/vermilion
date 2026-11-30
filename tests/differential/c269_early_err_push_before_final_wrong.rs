// expect: fail @ 8
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full }
fn push_then_err(s: &mut S, effects: &mut Vec<u64>, x: Option<u64>) -> (r: Result<(), E>)
    ensures
        r is Err ==> final(effects)@ == old(effects)@, // the push is not undone
{
    effects.push(s.n);
    let Some(_v) = x else {
        return Err(E::Full);
    };
    Ok(())
}
}
