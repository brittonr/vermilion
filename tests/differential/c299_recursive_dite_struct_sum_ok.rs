// expect: pass
// Recursive `spec fn` over a 1-constructor struct `Seq` with `drop_last`/`last`
// (`dite` reduction via `dif_pos`/`dif_neg`, 1-constructor struct `.proj`
// unification via `dsimp`, and `eq_self`/`ite_true` branch-split simplification).
use vstd::prelude::*;
verus! {

pub struct Interval {
    pub lo: u64,
    pub hi: u64,
}

spec fn is_canonical(s: Seq<Interval>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).lo < s[i].hi)
    && (forall|i: int, j: int|
        0 <= i < j < s.len() ==> (#[trigger] s[i]).hi < (#[trigger] s[j]).lo)
}

spec fn sum_lens(s: Seq<Interval>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_lens(s.drop_last()) + (s.last().hi - s.last().lo)
    }
}

proof fn lemma_sum_bounded(s: Seq<Interval>)
    requires
        is_canonical(s),
    ensures
        0 <= sum_lens(s) <= u64::MAX,
        s.len() > 0 ==> sum_lens(s) <= s.last().hi,
    decreases s.len(),
{
    if s.len() == 0 {
    } else if s.len() == 1 {
        assert(s.drop_last().len() == 0);
        assert(sum_lens(s.drop_last()) == 0);
        assert(s.last() == s[0]);
        assert(s[0].lo < s[0].hi);
        assert(sum_lens(s) == s[0].hi - s[0].lo);
    } else {
        let prefix = s.drop_last();
        assert(is_canonical(prefix)) by {
            assert forall|i: int| 0 <= i < prefix.len() implies (#[trigger] prefix[i]).lo < prefix[i].hi by {
                assert(prefix[i] == s[i]);
            }
            assert forall|i: int, j: int|
                0 <= i < j < prefix.len() implies (#[trigger] prefix[i]).hi < (#[trigger] prefix[j]).lo by {
                assert(prefix[i] == s[i]);
                assert(prefix[j] == s[j]);
            }
        }
        lemma_sum_bounded(prefix);
        let n = s.len() - 1;
        assert(prefix.last() == s[n - 1]);
        assert(s.last() == s[n]);
        assert(s[n - 1].hi < s[n].lo);
        assert(s[n].lo < s[n].hi);
        assert(sum_lens(prefix) <= s[n - 1].hi);
        assert(sum_lens(s) == sum_lens(prefix) + (s[n].hi - s[n].lo));
    }
}

} // verus!
