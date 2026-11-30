// expect: pass
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full, Empty }

// A user helper returning `Result`: its own `?` sits in a `match` arm whose
// other arm returns early, and its contract states the Ok payload and the
// two error values.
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

// `?` on the helper's `Result`, inside a `match` arm whose other arm
// returns early; both mutable parameters are `final`-unchanged on the error
// paths and written on the success path.
fn step(s: &mut S, effects: &mut Vec<u64>, x: Option<u64>, y: Option<u64>) -> (r: Result<(), E>)
    requires
        old(s).n < u64::MAX,
        x is Some ==> x->Some_0 == old(s).n,
    ensures
        r is Err ==> final(s).n == old(s).n && final(effects)@ == old(effects)@,
        r is Err ==> (x is Some && y is None ==> r == Err::<(), E>(E::Full)),
        r is Err ==> (x is None ==> r == Err::<(), E>(E::Empty)),
        r is Ok ==> final(s).n == old(s).n + 1 && final(effects)@ == old(effects)@.push(old(s).n),
{
    match x {
        Some(v) => {
            let w = fetch(x, y)?;
            // Read the joined `Continue` payload; its type fact closes this.
            assert(w <= u64::MAX);
            effects.push(v);
            s.n = s.n + 1;
            Ok(())
        }
        None => return Err(E::Empty),
    }
}
}
