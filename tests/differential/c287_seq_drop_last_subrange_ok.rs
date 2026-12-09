// expect: pass
// Seq prefix-subrange `drop_last`/`last` and `push`/`update` identities
// (`Vermilion.Seq.{dropLast_push,last_push,dropLast_update_last,last_update_last,dropLast_subrange_succ,last_subrange_succ}`).
use vstd::prelude::*;
verus! {

proof fn lemma_seq_subrange_push_update(s: Seq<u64>, idx: int, x: u64)
    requires
        0 <= idx < s.len(),
    ensures
        s.subrange(0, idx + 1).drop_last() =~= s.subrange(0, idx),
        s.subrange(0, idx + 1).last() == s[idx],
        s.push(x).drop_last() =~= s,
        s.push(x).last() == x,
        s.update(s.len() - 1, x).drop_last() =~= s.drop_last(),
        s.update(s.len() - 1, x).last() == x,
{
}

} // verus!
