// expect: fail @ 27
// Fail-closed negative guard for chained `Result` match joins:
// claiming `a + alen < u64::MAX` (strict) when `a + alen == u64::MAX` returns `Ok` must fail.
use vstd::prelude::*;
verus! {

pub enum RangeErr {
    Zero,
    Overflow,
}

fn check_nonzero_end(base: u64, len: u64) -> (res: Result<u64, RangeErr>)
    ensures
        res is Ok <==> (base > 0 && base + len <= u64::MAX),
{
    if base == 0 {
        return Err(RangeErr::Zero);
    }
    match base.checked_add(len) {
        Some(end) => Ok(end),
        None => Err(RangeErr::Overflow),
    }
}

fn check_pair_wrong(a: u64, alen: u64) -> (res: Result<(), RangeErr>)
    ensures
        res is Ok <==> (a > 0 && a + alen < u64::MAX),
{
    match check_nonzero_end(a, alen) {
        Ok(_) => Ok(()),
        Err(e) => Err(e),
    }
}

} // verus!
