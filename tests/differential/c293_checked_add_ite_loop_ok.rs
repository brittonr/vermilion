// expect: pass
// Loop with `checked_add` (`Option` over `ite`) and 2-variable pairwise sorted
// non-overlapping invariant preservation (`reduceIteAccessors`, `vrml_fast_omega`,
// `qsTryLoopStepFastPath`, and pairwise trichotomy).
use vstd::prelude::*;
verus! {

pub struct Seg {
    pub start: u64,
    pub len: u64,
}

fn validate_sorted_segs(segs: &[Seg]) -> (res: Result<(), ()>)
    ensures
        res.is_ok() ==> (forall|a: int, b: int|
            0 <= a < b < segs@.len() ==>
                (#[trigger] segs@[a]).start < (#[trigger] segs@[b]).start
                && segs@[a].start + segs@[a].len <= segs@[b].start),
{
    let mut prev_start: u64 = 0;
    let mut prev_end: u64 = 0;
    let mut i: usize = 0;
    while i < segs.len()
        invariant
            0 <= i <= segs@.len(),
            forall|a: int, b: int|
                0 <= a < b < i ==>
                    (#[trigger] segs@[a]).start < (#[trigger] segs@[b]).start
                    && segs@[a].start + segs@[a].len <= segs@[b].start,
            i > 0 ==> prev_start == segs@[i - 1].start,
            i > 0 ==> prev_end == segs@[i - 1].start + segs@[i - 1].len,
        decreases segs@.len() - i,
    {
        let s = &segs[i];
        let end = match s.start.checked_add(s.len) {
            Some(v) => v,
            None => return Err(()),
        };
        if i > 0 && (s.start <= prev_start || s.start < prev_end) {
            return Err(());
        }
        prev_start = s.start;
        prev_end = end;
        i = i + 1;
    }
    Ok(())
}

} // verus!
