// expect: pass
// Binary search over pairwise strictly sorted `Seq<u64>` with `mid = lo + (hi - lo) / 2`
// (`vrml_emod_eq_of_lt` symbolic `usizeMod` + `ediv_lt_of_lt_pos` + pairwise trichotomy).
use vstd::prelude::*;
verus! {

spec fn strictly_sorted(s: Seq<u64>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]) < (#[trigger] s[b])
}

fn bsearch_u64(s: &[u64], key: u64) -> (found: bool)
    requires
        strictly_sorted(s@),
    ensures
        found <==> (exists|i: int| 0 <= i < s@.len() && #[trigger] s@[i] == key),
{
    let mut lo: usize = 0;
    let mut hi: usize = s.len();
    while lo < hi
        invariant
            0 <= lo <= hi <= s@.len(),
            strictly_sorted(s@),
            forall|j: int| 0 <= j < lo ==> (#[trigger] s@[j]) < key,
            forall|j: int| hi <= j < s@.len() ==> key < (#[trigger] s@[j]),
        decreases hi - lo,
    {
        let mid: usize = lo + (hi - lo) / 2;
        if key < s[mid] {
            hi = mid;
        } else if key > s[mid] {
            lo = mid + 1;
        } else {
            return true;
        }
    }
    false
}

} // verus!
