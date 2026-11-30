// expect: fail @ 9
use vstd::prelude::*;
verus! {
pub struct S { pub n: u64 }
pub enum E { Full }
fn bump_then_err(s: &mut S, full: bool) -> (r: Result<(), E>)
    requires old(s).n < u64::MAX,
    ensures
        r is Err ==> final(s).n == old(s).n, // the bump is not undone
{
    if full {
        s.n = s.n + 1;
        return Err(E::Full);
    }
    Ok(())
}
}
