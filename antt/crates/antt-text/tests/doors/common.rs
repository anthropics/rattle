


























                .term(shown.names(), shown.term())
                .with_level_names(shown.level_names().to_vec())
                .with_output_cap(print::SHOWN_BYTES)
            .join()
            .unwrap_or_else(|failure| std::panic::resume_unwind(failure)),
            antt_terms::error::Part::Limit(limit) => words::in_words(limit).to_string(),
            antt_terms::error::Part::Term(_) => "<term>".to_string(),
            antt_terms::error::Part::Words(words) => words.clone(),
            panic!("no answer in five minutes: {suspect}")
            print::Printer::new(over.terms(), over.items(), over.stack())
        ..constant("loop")
        .expect("the circle")
        .expect("Two")
        // (it answered, or failed in words of its own)
        // (nobody is waiting any more if this comes after the five minutes)
        _ => body
        antt_terms::error::Part::Limit(limit) => words::in_words(limit).to_string(),
        antt_terms::error::Part::Term(shown) => {
        antt_terms::error::Part::Words(words) => words.clone(),
        at: "the budget",
        body();
        boundary: vec![(at_end(ts, 0, Tm::I0), base), (at_end(ts, 0, Tm::I1), base)],
        boundary: vec![],
        cons,
        dims: vec!["i".into()],
        dims: vec![],
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
        fields: vec![],
        fields: vec![],
        indices: vec![],
        let _ = done.send(());
        let one = |part: &antt_terms::error::Part| match part {
        level: zero(),
        level: zero(),
        level_names: vec![],
        level_names: vec![],
        name: name.into(),
        name: name.into(),
        name: name.into(),
        params: vec![],
        params: vec![],
        self.parts().iter().map(one).collect()
        sort: 0,
        sorts,
        target_indices: vec![],
        words,
        write!(f, "{}: \"{}\"", self.at, self.words)
        }
        }
        };
     without passing `step()` once per iteration (or charging the count ahead)",
    "no recursion or loop in the kernel runs for a number of iterations that VALUES decide […] \
    apps(ts, former, xs)
    ConSig {
    data(vec![sort], cons)
    DataSig {
    drop(worker);
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn words(&self) -> String {
    fn words(&self) -> String;
    g.add_data(&plain("S¹", vec![constant("base"), lp]))
    g.add_data(&plain("Two", vec![constant("a"), constant("b")]))
    g.finish_checking(load);
    g: &mut Globals,
    items: [PreparedItem; N],
    let (done, answer) = std::sync::mpsc::channel();
    let (ts, own) = (g.terms(), g.next_data_id());
    let base = point(ts, own, 0, &[]);
    let body = std::thread::spawn(move || {
    let former = ts.add(Tm::DataTy(SortRef { data, sort: 0 }, levels(ts, ls)));
    let ids: Vec<_> = ls.iter().map(|l| ts.level(l.clone())).collect();
    let load = g.begin_checking(&items.each_ref());
    let lp = ConSig {
    let mut worker = load.worker(g.limits().stack);
    let one = |part: &antt_terms::error::Part| match part {
    let over = over.of(refused);
    let sort = SortSig {
    let verdict = (items.into_iter()).try_for_each(|item| worker.check(item).verdict);
    Level::constant(0)
    Level::param(LevelParam(0), 0)
    match answer.recv_timeout(std::time::Duration::from_secs(300)) {
    pub at: &'static str,
    pub words: &'static str,
    RecordSig {
    refused.parts().iter().map(one).collect()
    Said {
    ts.add(Tm::CofEq(var(ts, i), ts.add(end)))
    ts.add(Tm::Con(ConRef { data, con }, ts.args(xs)))
    ts.add(Tm::Type(ts.level(l)))
    ts.add(Tm::Var(Ix(i)))
    ts.level_args(&ids)
    verdict
    xs.iter().fold(f, |f, &x| ts.add(Tm::App(f, x)))
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
#![allow(dead_code)]
#[derive(Clone, Copy)]
) -> Result<(), antt_terms::Error> {
);
// (each file that has this module uses a part of it)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! to say in a failure which sentence of a document is at stake.
//! What the tests of the kernel's public API share: short ways to write terms and declarations, and
/// [`said`] prints the terms.
/// `c xs`: the form of a point constructor.
/// `data name : Type 0` with the constructors `cons`.
/// `data S¹ : Type 0 = base | loop [i] [i = 0 ↦ base | i = 1 ↦ base]`.
/// `data Two : Type 0 = a | b`.
/// `data … : Type 0` with the sorts `sorts` and the constructors `cons`.
/// `i = end`, for the variable of index `i` and the endpoint `end`.
/// `items` as one load on this thread: checked in order up to the first refusal, which comes back, and installed so far.
/// `record name : Type 0` with no field.
/// `Type l`.
/// `X {ls} xs`, for the first sort `X` of `data`.
/// A constructor of sort #0 with no field, index or dimension.
/// A sentence on the budget.
/// A sentence that a test holds, as its failure message names it: where it stands, and its words.
/// look at if no answer comes.
/// Runs `body` on a thread of its own and gives it five minutes, far longer than it needs. For work
/// The first level parameter of the declaration being written.
/// The load's end spends every other prepared id.
/// What `refused` says, its terms printed over `over`, the `Showing` of whatever refused.
/// What a refusal says without its kind, with `<term>` where it shows a term: for a test that holds its words.
/// whose answer is the same however it is done, so that only the time tells. `suspect` says what to
impl std::fmt::Display for Said {
impl Words for antt_terms::Error {
pub const fn budget(words: &'static str) -> Said {
pub const NO_LOOP_UNCOUNTED: Said = budget(
pub fn alpha() -> Level {
pub fn apps(ts: &Terms, f: TmId, xs: &[TmId]) -> TmId {
pub fn at_end(ts: &Terms, i: u32, end: Tm) -> TmId {
pub fn circle(g: &mut Globals) -> DataId {
pub fn constant(name: &str) -> ConSig {
pub fn data(sorts: Vec<SortSig>, cons: Vec<ConSig>) -> DataSig {
pub fn empty_record(name: &str) -> RecordSig {
pub fn levels(ts: &Terms, ls: &[Level]) -> LevelArgs {
pub fn loaded<const N: usize>(
pub fn plain(name: &str, cons: Vec<ConSig>) -> DataSig {
pub fn point(ts: &Terms, data: DataId, con: u32, xs: &[TmId]) -> TmId {
pub fn promptly(suspect: &str, body: impl FnOnce() + Send + 'static) {
pub fn said(refused: &antt_terms::Error, over: antt_terms::published::Showing<'_>) -> String {
pub fn sort(ts: &Terms, data: DataId, ls: &[Level], xs: &[TmId]) -> TmId {
pub fn two(g: &mut Globals) -> DataId {
pub fn universe(ts: &Terms, l: Level) -> TmId {
pub fn var(ts: &Terms, i: u32) -> TmId {
pub fn zero() -> Level {
pub struct Said {
pub trait Words {
pub use antt_text::{digest, hash, print, words};
use antt_terms::data::{ConSig, DataSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, Ix, LevelArgs, SortRef, Terms, Tm, TmId};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
