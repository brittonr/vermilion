// expect: pass
// Chained `Result` validation with `match` joins and checked addition
// (`vrml_datatype_cases` + `vrml_split_ifs_fast` + `collapseInRangeEmods`).
use vstd::prelude::*;
verus! {

pub enum RangeErr {
    Zero,
    Overflow,
}

fn check_nonzero_end(base: u64, len: u64) -> (res: Result<u64, RangeErr>)
    ensures
        res is Ok <==> (base > 0 && base + len <= u64::MAX),
        match res {
            Ok(end) => base > 0 && end == base + len && end <= u64::MAX,
            Err(RangeErr::Zero) => base == 0,
            Err(RangeErr::Overflow) => base > 0 && base + len > u64::MAX,
        },
{
    if base == 0 {
        return Err(RangeErr::Zero);
    }
    match base.checked_add(len) {
        Some(end) => Ok(end),
        None => Err(RangeErr::Overflow),
    }
}

fn check_pair(a: u64, alen: u64, b: u64, blen: u64) -> (res: Result<(), RangeErr>)
    ensures
        res is Ok <==> (a > 0 && a + alen <= u64::MAX && b > 0 && b + blen <= u64::MAX),
{
    let _a_end = match check_nonzero_end(a, alen) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let _b_end = match check_nonzero_end(b, blen) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok(())
}

} // verus!
