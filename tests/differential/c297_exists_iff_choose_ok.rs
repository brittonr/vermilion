// expect: pass
// Point-set `Iff` + `choose` witness equivalence over `Seq::subrange(0, s.len())`
// (`fireChooseSpecMP`, pure MetaM `qsTryExistsWitness`, `Iff` splitting under `∀`,
// and `Vermilion.Seq.subrange_zero_of_eq_len`).
use vstd::prelude::*;
verus! {

pub struct Interval {
    pub lo: u64,
    pub hi: u64,
}

spec fn point_in_any(x: u64, s: Seq<Interval>) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lo <= x && x < s[i].hi
}

proof fn lemma_subrange_full_equiv(s: Seq<Interval>, n: int)
    requires
        n == s.len(),
    ensures
        forall|x: u64| point_in_any(x, s.subrange(0, n)) <==> point_in_any(x, s),
{
    assert forall|x: u64| point_in_any(x, s.subrange(0, n)) <==> point_in_any(x, s) by {
        if point_in_any(x, s.subrange(0, n)) {
            let k = choose|i: int| 0 <= i < s.subrange(0, n).len()
                && (#[trigger] s.subrange(0, n)[i]).lo <= x
                && x < s.subrange(0, n)[i].hi;
            assert(0 <= k < s.len() && s[k].lo <= x && x < s[k].hi);
        }
        if point_in_any(x, s) {
            let k = choose|i: int| 0 <= i < s.len()
                && (#[trigger] s[i]).lo <= x
                && x < s[i].hi;
            assert(0 <= k < s.subrange(0, n).len()
                && s.subrange(0, n)[k].lo <= x
                && x < s.subrange(0, n)[k].hi);
        }
    }
}

} // verus!
