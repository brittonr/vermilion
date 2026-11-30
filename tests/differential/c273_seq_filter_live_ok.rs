// expect: pass
// Gap 4: `live` keeps the positive elements. The always-on vstd facts
// (`lemma_filter_len`, `lemma_filter_pred`, `lemma_filter_contains`,
// `filter_distributes_over_add`) prove the predicate, membership,
// distribution and bound. The reverse-membership and push lemmas are
// opt-in (`group_seq_extra`): the push proof fns broadcast that group
// (its mirrored facts resolve through the hint registry), while the
// reverse-membership proof fn calls the lemma concretely at `u64`.
use vstd::prelude::*;
verus! {
pub open spec fn live(s: Seq<u64>) -> Seq<u64> {
    s.filter(|x: u64| x > 0)
}

// `lemma_filter_pred` (a conjunct of `filter_lemma`): kept elements are live.
proof fn kept_are_live(s: Seq<u64>, i: int)
    requires 0 <= i < live(s).len(),
    ensures live(s)[i] > 0,
{
}

// `lemma_filter_contains` (a conjunct of `filter_lemma`): a live original
// element is kept.
proof fn positive_is_kept(s: Seq<u64>, i: int)
    requires 0 <= i < s.len(), s[i] > 0,
    ensures live(s).contains(s[i]),
{
}

// `lemma_filter_contains_rev`: the other membership direction, a separate
// opt-in vstd lemma (not one of `filter_lemma`'s three conjuncts). A
// concrete call instantiates the generic lemma at `u64`, so its fact is
// usable without a generic `Decidable` instance.
proof fn live_was_original(s: Seq<u64>, x: u64)
    requires live(s).contains(x),
    ensures s.contains(x),
{
    s.lemma_filter_contains_rev(|y: u64| y > 0, x);
}

// `filter_distributes_over_add`.
proof fn live_splits(a: Seq<u64>, b: Seq<u64>)
    ensures live(a + b) == live(a) + live(b),
{
}

// `lemma_filter_push`: `push`'s interaction with `filter`, i.e. vstd's
// defining `drop_last` recursion written forwards. Opt-in in vstd.
proof fn live_push(s: Seq<u64>)
    ensures live(s.push(3)) == live(s).push(3),
{
    broadcast use Seq::group_seq_extra;
}

// `lemma_filter_len_push`: the length effect of the same push interaction.
proof fn live_push_len(s: Seq<u64>)
    ensures live(s.push(3)).len() == live(s).len() + 1,
{
    broadcast use Seq::group_seq_extra;
}

// `lemma_filter_len` (a conjunct of `filter_lemma`) / `live_bounded`.
proof fn live_bounded(s: Seq<u64>)
    ensures live(s).len() <= s.len(),
{
}

// The `Vec` length case: the same bound through a `Vec` view.
proof fn live_vec_bounded(v: &Vec<u64>)
    ensures live(v@).len() <= v.len(),
{
}

// `filter_lemma`: the three conjuncts as one obligation set.
proof fn live_lemma(s: Seq<u64>)
    ensures
        forall|i: int| 0 <= i < live(s).len() ==> live(s)[i] > 0,
        forall|i: int| 0 <= i < s.len() && s[i] > 0
            ==> live(s).contains(s[i]),
        live(s).len() <= s.len(),
{
}
}
