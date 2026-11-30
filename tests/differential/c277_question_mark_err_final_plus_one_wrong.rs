// expect: fail @ 27
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full, Empty }

fn fetch(x: Option<u64>, y: Option<u64>) -> (r: Result<u64, E>)
    ensures
        x is Some && y is Some ==> r == Ok::<u64, E>(x->Some_0),
        x is Some && y is None ==> r == Err::<u64, E>(E::Full),
        x is None ==> r == Err::<u64, E>(E::Empty),
{
    match x {
        Some(v) => {
            let _w = y.ok_or(E::Full)?;
            Ok(v)
        }
        None => return Err(E::Empty),
    }
}

// The negative of c276's Err claim: the error paths leave `s.n` untouched,
// so `final(s).n == old(s).n + 1` must fail in both verifiers.
fn step(s: &mut S, effects: &mut Vec<u64>, x: Option<u64>, y: Option<u64>) -> (r: Result<(), E>)
    requires old(s).n < u64::MAX,
    ensures
        r is Err ==> final(s).n == old(s).n + 1, // untouched on the error path
{
    match x {
        Some(v) => {
            let _w = fetch(x, y)?;
            effects.push(v);
            s.n = s.n + 1;
            Ok(())
        }
        None => return Err(E::Empty),
    }
}
}
