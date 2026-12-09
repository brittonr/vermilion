// expect: fail @ 14
// Fail-closed negative control for return-position datatype `if/else`:
// claiming `res is Ok <==> a_hi < b_lo` fails when `a_hi == b_lo`.
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CheckErr {
    Overlap,
}

pub fn ensure_disjoint_flag_wrong(a_hi: u64, b_lo: u64) -> (res: Result<bool, CheckErr>)
    ensures
        res is Ok <==> a_hi < b_lo,
        res is Ok ==> res->Ok_0 == true,
{
    let ok = a_hi <= b_lo;
    if ok {
        Ok(true)
    } else {
        Err(CheckErr::Overlap)
    }
}

} // verus!
