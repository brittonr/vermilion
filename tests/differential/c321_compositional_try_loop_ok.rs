// expect: pass
// Positive parity test for Stage 0 compositional `?` early-return vacuity,
// zero-unfold loop induction + loop-exit equality substitution, and `e % M = e`
// invariant clip rewriting under transitive monolithic specs.
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone)]
pub enum DemoErr {
    Bad,
}

#[derive(Copy, Clone)]
pub struct Span {
    pub base: u64,
    pub len: u64,
}

pub open spec fn spec_span_valid(sp: Span) -> bool {
    sp.len > 0 && (sp.base as int) + (sp.len as int) <= u64::MAX as int
}

pub open spec fn spec_spans_disjoint(a: Span, b: Span) -> bool {
    (a.base as int) + (a.len as int) <= (b.base as int)
        || (b.base as int) + (b.len as int) <= (a.base as int)
}

pub open spec fn spec_span_checked(s: Seq<u8>, sp: Span) -> bool {
    spec_span_valid(sp) && s.len() >= 1 && (sp.base as int) < (s.len() as int)
}

pub fn check_one_span(s: &[u8], sp: Span) -> (res: Result<(), DemoErr>)
    requires
        spec_span_valid(sp),
    ensures
        match res {
            Ok(()) => spec_span_checked(s@, sp),
            Err(_) => true,
        },
{
    if s.len() == 0 || sp.base >= (s.len() as u64) {
        return Err(DemoErr::Bad);
    }
    Ok(())
}

pub fn check_all_spans(s: &[u8], spans: &[Span], n: usize) -> (res: Result<(), DemoErr>)
    requires
        n <= spans@.len(),
        forall|k: int| 0 <= k < (n as int) ==> spec_span_valid(spans@[k]),
    ensures
        match res {
            Ok(()) => forall|k: int| 0 <= k < (n as int) ==> spec_span_checked(s@, spans@[k]),
            Err(_) => true,
        },
{
    let mut i: usize = 0;
    while i < n
        invariant
            n <= spans@.len(),
            0 <= i <= n,
            forall|k: int| 0 <= k < (n as int) ==> spec_span_valid(spans@[k]),
            forall|k: int| 0 <= k < (i as int) ==> spec_span_checked(s@, spans@[k]),
        decreases n - i,
    {
        let sp = spans[i];
        assert(spec_span_valid(sp));
        check_one_span(s, sp)?;
        i = i + 1;
    }
    Ok(())
}

} // verus!
