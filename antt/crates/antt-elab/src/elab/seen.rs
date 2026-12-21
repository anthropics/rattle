// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one declaration group's elaboration may learn of OTHER declarations, and the only way it
//! learns it. The elaborator's [`Table`], the kernel's [`Globals`] and
//! the group's [`Recorder`] are private fields of [`Seen`]. One method gives them out,
//! [`Seen::parts`], and a lint asks each use for its reason. A method that answers from a declaration lists the read for the cache itself (of a row: notes the look,
//! [`Seen::row`]).
//!
//! WHAT THIS DOES NOT PREVENT.
//! - A method whose doc says "No read" lists nothing, and says why. Nor does a read by an id that no
//!   item has.
//! - [`Seen::printer`], [`Seen::every_derived`] and [`Seen::every_derived_with_its_declaration`] list
//!   nothing either: a lint asks each use of the three for its reason.
//! - [`Seen::data_read`] and [`Seen::record_read`] hand out the kernel's whole declaration; a lint
//!   keeps code from the four fields that are no part of its interface.
//! - The session's own code holds a table: there the lints of
//!   `crates/antt-elab/clippy.toml` are all that stands.
//! - A question added to `directory.rs` must note its look by hand: no lint sees one that does
//!   not.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "this is where the elaborator's reads of other declarations are made and listed"
)]

use antt_terms::Globals;
use antt_terms::syntax::{DataId, DefId, RecordId, SortRef, Terms, TmId};
use antt_text::names::{Made, Segment, lifted_out, segments};

use super::OfTheHeader as Of;
use super::{KernelRef, Place, Table, derived};
use crate::ast::{GlobalId, ImplicitBinder};
pub use crate::incr::row::Row;
use crate::incr::{ReadKind, Recorder};

/// The most nodes that the body of a plain shorthand may have ([`Seen::stands_for_within`]).
const SHORTHAND_NODES: usize = 256;

/// The most steps in which [`Seen::computes_to`] types and computes a call.
const STEPS_OF_A_CLOSED_CALL: u64 = 2_048;

/// How many calls may run out of those steps in one walk before no more are tried.
const DEAR_CALLS: u32 = 16;

/// The most bytes of a literal in a datum that is shown for a call.
const BYTES_OF_A_LITERAL: usize = 16;

/// The most names that one walk may have paid for ([`Unfolded`]): half of what the copier unfolds in one walk, since it may ask about one more than once.
const MOST_PAID: usize = antt_text::copy::UNFOLDINGS as usize / 2;

/// A term that is to be printed and has more nodes than this is copied as it is: [`Seen::twins_folded`] folds nothing in it. It is also the most nodes that one
/// such fold looks at, all told. Past it a twin is shown as its body, or, where that cannot be written or nothing unfolds, by its mark or its own name.
const MOST_LOOKED_AT: usize = 65_536;

/// The most steps that [`Seen::comes_to`] makes in one walk.
const MOST_STEPS: usize = 16_384;

/// The most nodes that one walk looks at, all told, to find out what can be shown unfolded: the arguments that it measures as trees ([`Seen::small_as_trees`]), the bodies that it
/// scans ([`Seen::unfolded`], [`Seen::holds_what_is_always_shown`]), what it looks through ([`Unfolded::draw`]), and every node that a pass visits which puts arguments in
/// ([`Seen::charged`]). Such a pass walks the body that it puts them into, and each argument that lands under a binder of that body. So a long case costs its length at each
/// step, and a function whose case holds its hypothesis under a binder of its own costs the square of the length of what it recurses down; and each of many calls may be
/// looked through as far as the room goes. A longer term without free variables is measured once in a walk, and the passes do not enter it: it is the same under any
/// binders ([`Unfolded::known`], [`WORTH_REMEMBERING`]).
/// A walk that begins in a trial run of the help with `unfolding` has a sixteenth of this, since a refusal may get many such runs.
const MOST_MEASURED: usize = 4_000_000;

/// An argument of more nodes than this is measured node by node, and what is found is remembered for the walk ([`Seen::small_as_trees`], [`Unfolded::known`]).
const WORTH_REMEMBERING: usize = 64;

/// What one copier shows unfolded in the term that it is walking over ([`Seen::stands_for`], [`Seen::call_read`]).
///
/// BY TRIAL: the term is walked with all unfolded that can be, and the copy is laid out ([`Seen::count`]). If the room gave out on the way, or the text is cut, or holds an
/// eliminator in the kernel's form ([`shows_no_hindrance`]), the copier walks over the term again, and then nothing is unfolded but a plain shorthand and what antt numbered,
/// and a closed call of a name that no text writes is shown as the datum that it computes to ([`Seen::stands_for_within`]). Otherwise the copy stands, also where a name in it keeps its mark because it did not unfold: that mark would stand in the shorter
/// text too, beside the marks of all that did. The text is not read back, so the trial does not know that it pastes.
/// In a goal's record, what the copy still marks is bound by `let`s in a last walk, whose copy stands if it holds no mark and passes the trial ([`Seen::beneath_lets`]; in the first copy's place the copier asks more).
/// THE ROOM only bounds the work of a walk that unfolds: as many nodes as the print may have bytes ([`one_line_of`]), since a node that is written writes a byte or more.
/// A HOVER'S TYPE IS NOT TRIED ([`Place::untried`]): there is one walk, and its copy stands. A name that is met once the room has given out keeps its mark.
#[derive(Default)]
pub(crate) struct Unfolded {
    left: std::cell::Cell<usize>,
    /// the room gave out in this walk
    fell_short: std::cell::Cell<bool>,
    /// something was unfolded in this walk that is no plain shorthand and that antt did not number, so the copy is to be tried
    tried: std::cell::Cell<bool>,
    /// [`antt_text::copy::Walked::again`]
    again: std::cell::Cell<bool>,
    /// the definitions that `let`s bind in the last walk, each with the value of its `let` ([`Seen::beneath_lets`])
    bound: std::cell::RefCell<Vec<(antt_text::copy::Instance, TmId)>>,
    /// the shift of the term beneath those `let`s
    moved: std::cell::RefCell<super::termmap::Moved>,
    /// the most bytes of the copy beneath those `let`s, if that is less than a print on one line may have
    most_with_lets: std::cell::Cell<Option<usize>>,
    /// the room of a first walk
    whole: std::cell::Cell<usize>,
    /// how many calls ran out of steps in this walk ([`DEAR_CALLS`])
    dear: std::cell::Cell<u32>,
    /// how many level parameters have names in this copy: one past them is a level metavariable
    levels_named: std::cell::Cell<usize>,
    /// how many steps [`Seen::comes_to`] has made
    steps: std::cell::Cell<usize>,
    /// how many nodes may still be looked at ([`MOST_MEASURED`])
    trees: std::cell::Cell<usize>,
    /// what this walk has measured ([`Seen::small_as_trees`]): each node's size, and whether it has free variables
    known: std::cell::RefCell<super::termmap::Measures>,
    /// What has been paid for inside something unfolded, with what it stands for. The copier asks about each again when it comes to it, which then costs nothing.
    paid: std::cell::RefCell<Vec<(TmId, TmId)>>,
    /// the definitions that have been found to have a name here
    named: std::cell::RefCell<crate::hash::Set<DefId>>,
    /// the items that [`Seen::can_be_written`] has found to be written as they stand
    plain: std::cell::RefCell<crate::hash::Set<antt_text::copy::Referent>>,
    /// the stuck eliminators that have been paid for, and stay as they are
    stay: std::cell::RefCell<Vec<TmId>>,
    /// the symbols of the `unfolding` line of the declaration in whose body the term is shown ([`Place::symbols`]); none where the copier is told of no place
    assumed: super::LineSymbols,
    /// the definitions that the task has unfolded ([`Place::read`]); none where the copier is told of no place
    read: super::BodiesRead,
    /// [`Place::opened`]; none where the copier is told of no place
    opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    /// [`Place::untried`]
    untried: bool,
    /// [`Self::copy`]'s nodes: by the definition's type or body, and the node of that
    copies: std::cell::RefCell<crate::hash::Map<TmId, crate::hash::Map<TmId, TmId>>>,
    /// A copy that was told no cap has a goal's room: it is all that its reader is shown, and nothing cuts it ([`Seen::for_a_declared_type`]).
    shown_whole: bool,
}

impl Unfolded {
    /// [`one_line_of`], taking a copy with no cap as a goal's where [`Self::shown_whole`] is set.
    fn one_line_of(&self, cap: Option<usize>) -> usize {
        one_line_of(cap.or(self.shown_whole.then_some(crate::report::GOAL_PRINT_CAP)))
    }

    /// `part` of `whole`, an admitted definition's type or body, in nodes that are made for that definition alone, each once. What is remembered here and in the copier goes by the
    /// node, and two definitions share a node or not by how they came into the session.
    fn copy(&self, ts: &antt_terms::syntax::Terms, whole: TmId, part: TmId) -> TmId {
        let mut copies = self.copies.borrow_mut();
        crate::evacuate::copied_in(ts, 0, &[part], copies.entry(whole).or_default())[0]
    }

    /// One node more is looked at. (It counts toward [`MOST_MEASURED`] too, which [`Self::trying`] does not give back: many calls may each be looked through as far as the
    /// room goes, and fail.)
    fn draw(&self) -> Option<()> {
        self.to_measure()?;
        self.measured(1);
        let left = self.left.get().checked_sub(1);
        self.fell_short.set(self.fell_short.get() || left.is_none());
        self.left.set(left?);
        Some(())
    }

    /// One step more of [`Seen::comes_to`]. `None`: there have been [`MOST_STEPS`] in this walk, which counts as room that gave out.
    fn step(&self) -> Option<()> {
        let steps = self.steps.get() + 1;
        self.steps.set(steps);
        self.fell_short
            .set(self.fell_short.get() || steps > MOST_STEPS);
        (steps <= MOST_STEPS).then_some(())
    }

    /// How many nodes more may be looked at ([`MOST_MEASURED`]). `None`: none, which counts as room that gave out.
    fn to_measure(&self) -> Option<usize> {
        let left = self.trees.get();
        self.fell_short.set(self.fell_short.get() || left == 0);
        (left > 0).then_some(left)
    }

    /// `nodes` more have been looked at. If none are left, the room has given out.
    fn measured(&self, nodes: usize) {
        let left = self.trees.get().saturating_sub(nodes);
        self.fell_short.set(self.fell_short.get() || left == 0);
        self.trees.set(left);
    }

    /// `t` is paid for, and stands for `meant`. `None`: more than [`MOST_PAID`] are, which counts as room that gave out. The copier unfolds only so many in
    /// one walk, and writes the rest by their names (`antt_text::copy`'s `UNFOLDINGS`).
    fn pay(&self, t: TmId, meant: TmId) -> Option<()> {
        let mut paid = self.paid.borrow_mut();
        paid.push((t, meant));
        self.fell_short
            .set(self.fell_short.get() || paid.len() > MOST_PAID);
        (paid.len() <= MOST_PAID).then_some(())
    }

    fn paid_for(&self, t: TmId) -> Option<TmId> {
        let paid = self.paid.borrow();
        paid.iter()
            .find(|(of, _)| *of == t)
            .map(|(_, meant)| *meant)
    }

    /// `work`, all or nothing: if it answers `None`, the room that it drew and what it paid for are given back, but not what it spent of [`MOST_MEASURED`].
    fn trying<T>(&self, work: impl FnOnce() -> Option<T>) -> Option<T> {
        let before = (
            self.left.get(),
            self.paid.borrow().len(),
            self.stay.borrow().len(),
        );
        let done = work();
        if done.is_none() {
            self.left.set(before.0);
            self.paid.borrow_mut().truncate(before.1);
            self.stay.borrow_mut().truncate(before.2);
        }
        done
    }
}

/// `ask`, for a copier, which lasts for one print: each name is asked about once, and what the answer reads is listed then.
fn once_a_name<T: Clone>(ask: impl Fn(&str) -> T) -> impl Fn(&str) -> T {
    let known = std::cell::RefCell::new(crate::hash::TextMap::<String, T>::default());
    move |name| {
        let had = known.borrow().get(name).cloned();
        had.unwrap_or_else(|| {
            let answer = ask(name);
            known.borrow_mut().insert(name.to_string(), answer.clone());
            answer
        })
    }
}

/// The most bytes that the print of a copy may have on one line if what cannot be named is to be shown unfolded in it, for a copier that was told `cap`
/// (`antt_text::copy::Copier::with_output_cap`). A copy for a goal's record is told [`crate::report::GOAL_PRINT_CAP`], and has that room; so has one that is told [`crate::report::COMPUTED_PRINT_CAP`]. Every other copy has a message's
/// ([`crate::report::PRINT_CAP`]), whatever it was told: a hover's type for a program may be megabytes long. (The bounds on a walk's work do not go by the cap.)
fn one_line_of(cap: Option<usize>) -> usize {
    match cap {
        Some(crate::report::GOAL_PRINT_CAP | crate::report::COMPUTED_PRINT_CAP) => {
            crate::report::GOAL_PRINT_CAP
        }
        _ => crate::report::PRINT_CAP,
    }
}

/// Whether `text`, a printed term with all unfolded that can be, is to stand: it is not cut and no longer than `most` bytes, and holds no eliminator in the kernel's form. That
/// form is `elim X {0} …`: a name, or a mark for one, and then a brace. The surface's is `elim x as …`, and what it eliminates stands in brackets unless it is a name alone.
/// Beside the kernel's form the marks are kept: without them the print would look as if it could be pasted. A mark (`‹private …›`) is itself no hindrance: it stands for a
/// name that did not unfold, and would stand in the shorter text too. But a text with a mark in it cannot be pasted, so it is there to be read, and is held to what `antt check`
/// shows whole ([`crate::report::WHOLE_IN_TEXT`]): of a longer one a reader would see the beginning alone, and perhaps no mark.
fn shows_no_hindrance(text: &str, most: usize) -> bool {
    let kernels = |after: &str| {
        let name = match after.strip_prefix('‹').and_then(|mark| mark.find('›')) {
            Some(end) => &after[..'‹'.len_utf8() + end + '›'.len_utf8()],
            None => after.split(' ').next().unwrap_or(""),
        };
        !name.is_empty() && !name.starts_with('(') && after[name.len()..].starts_with(" {")
    };
    let most = match text.contains('‹') {
        true => most.min(crate::report::WHOLE_IN_TEXT),
        false => most,
    };
    text.len() <= most
        && !text.ends_with(antt_text::print::CUT_MARKER)
        && !text.match_indices("elim ").any(|(at, word)| {
            // (the word, and not the end of a name such as `prelim`)
            matches!(text[..at].chars().next_back(), None | Some(' ' | '(' | '⟨'))
                && kernels(&text[at + word.len()..])
        })
}

/// `f` applied to `args`, on terms: an argument is put into a λ that it meets, of whichever sort, past a typed binder's annotation. So `fid f = f` at
/// `fid (λ y. y) b` is `b`.
fn applied_on_terms<S: super::termmap::Steps>(
    ts: &Terms,
    s: &mut S,
    f: TmId,
    args: &[TmId],
) -> TmId {
    use antt_terms::syntax::Tm;
    args.iter().fold(f, |f, u| match ts.get(f) {
        Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => {
            let under = super::termmap::past_the_annotation(ts, s, under).unwrap_or(under);
            super::termmap::subst0(ts, s, under, *u)
        }
        _ => ts.add(Tm::App(f, *u)),
    })
}

/// Whether `t` is not an introduction that is applied or projected, for which antt synthesizes no type: `(λ⟨i⟩ …) @ r`, `(a, b).0 c`.
fn synthesizes_by_its_head(ts: &Terms, t: TmId) -> bool {
    use antt_terms::syntax::Tm;
    let mut head = t;
    loop {
        head = match ts.get(head) {
            Tm::App(f, _) | Tm::Proj(f, _) => f,
            Tm::ExtApp(parts) => ts.arg(parts, 0),
            _ => break,
        };
    }
    head == t
        || !matches!(
            ts.get(head),
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) | Tm::Rec(..)
        )
}

/// `t` as what is applied and its arguments.
fn spine_of(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
    let mut args = Vec::new();
    while let antt_terms::syntax::Tm::App(f, u) = ts.get(t) {
        args.push(u);
        t = f;
    }
    args.reverse();
    (t, args)
}

/// Whether `name` is that of a part of a definition which antt keeps apart, `f.@3` or `f.@call-1`. The members of a `mutual` block share such parts.
pub(crate) fn is_a_part(name: &str) -> bool {
    let last = name.rsplit('.').next().and_then(Made::at_the_start_of);
    matches!(last, Some((Made::Shared(_) | Made::Call(_), _)))
}

/// What is applied in `t`.
fn head_of(ts: &Terms, t: TmId) -> TmId {
    spine_of(ts, t).0
}

/// Of the body of a `let`: if it is `λ r̄. x ā`, with `x` the variable of the `let`, which stands nowhere in `ā`: how many λs `r̄` is. A component may be taken on the
/// way, `λ r̄. (x ā).k b̄`: functions of a `mutual` block that match on one type are the components of one eliminator's tuple (matches §11.9).
/// A λ over `𝕀` counts among `r̄`, and `x ā` may be applied at dimensions: `λ n. λ (i : 𝕀). (x n).1 @ i`.
fn applies_its_let(ts: &Terms, mut under: TmId) -> Option<usize> {
    use antt_terms::syntax::{Ix, Tm};
    let mut lams = 0;
    while let Tm::Lam(_, b) | Tm::ILam(_, b) = ts.get(under) {
        (under, lams) = (b, lams + 1);
    }
    let binders = lams as u32;
    let lacks_it = |a: TmId| !antt_text::print::occurs(ts, a, binders);
    loop {
        under = match ts.get(under) {
            Tm::App(f, a) if lacks_it(a) => f,
            Tm::ExtApp(run) if (1..run.len()).all(|k| lacks_it(ts.arg(run, k))) => ts.arg(run, 0),
            Tm::Proj(whole, _) => whole,
            Tm::Var(Ix(i)) if i == binders => return Some(lams),
            _ => return None,
        };
    }
}

/// Whether `let name = value` binds what a function by clauses was compiled to: an eliminator at its motives and cases, or, for a function that recurses below one
/// constructor, `Y.rec_below P (elim …)` (matches §11.7), which antt binds by the name `f.@elim`. No text can write that name.
fn binds_what_clauses_compile_to(ts: &Terms, name: antt_terms::syntax::Name, value: TmId) -> bool {
    matches!(ts.get(head_of(ts, value)), antt_terms::syntax::Tm::Elim(..))
        || Made::Eliminator.above(&ts.name_str(name)).is_some()
}

/// `t` with each `let f.@elim = …` put in (ζ): the compiler of matches binds eliminators so, in and around a recursion's step (matches §9.8a), and no text can write the name. Each is used once.
fn with_its_eliminators_put_in<S: super::termmap::Steps>(ts: &Terms, s: &mut S, t: TmId) -> TmId {
    use antt_terms::syntax::Tm;
    super::termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |s, _, node| match ts.get(node) {
        Tm::Let(name, _, value, body) if Made::Eliminator.above(&ts.name_str(name)).is_some() => {
            let put_in = super::termmap::subst0(ts, s, body, value);
            Some(with_its_eliminators_put_in(ts, s, put_in))
        }
        _ => None,
    })
}

/// The session as one group's elaboration sees it. A copy is as good as the original: it holds
/// three borrows, which are private.
/// ```compile_fail,E0603
/// fn from_outside(_: antt_elab::elab::seen::Seen<'_>) {}
/// ```
#[derive(Clone, Copy)]
pub(crate) struct Seen<'a> {
    table: &'a Table,
    globals: &'a Globals,
    /// the group's read recorder (one that is not enabled keeps no reads)
    rec: &'a Recorder,
    /// [`Seen::on_the_stack_of`]
    callers_stack: Option<antt_terms::StackBudget>,
    /// [`Seen::by_the_header_alone`]
    by_the_header_alone: bool,
}

/// Test hook: a display that answers otherwise, for the rule that no count goes by the display.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Display {
    AsItIs,
    /// every term is printed as `0`, and every name is out of reach
    Mute,
    /// every term is printed long, at one of 50 lengths
    Long,
    /// every name is out of reach
    OutOfReach,
    /// [`crate::session::CheckOptions::implicits_shown`]
    WithImplicits,
}

#[cfg(test)]
thread_local! {
    pub(crate) static DISPLAY: std::cell::Cell<Display> = const { std::cell::Cell::new(Display::AsItIs) };
}

/// Whether `name` is a part of one of the `operators`' names.
fn a_part_among<'n>(mut operators: impl Iterator<Item = &'n str>, name: &str) -> bool {
    operators.any(|o| super::parts_of(o).any(|part| part == name))
}

pub(crate) type Passed = (Vec<antt_terms::level::Level>, Vec<TmId>);

/// [`antt_text::copy::Copier::inside_blocks`]'s question, answered for the items that the answerer knows of.
type Also<'r> = Box<dyn Fn(antt_text::copy::Referent) -> Option<(u32, u32)> + 'r>;

/// What an interface read of a definition covers, and no more of the definition.
#[derive(Clone, Copy)]
pub(crate) struct DefIface<'a> {
    pub name: &'a std::sync::Arc<str>,
    pub level_params: u32,
    pub ty: TmId,
}

/// What a panic says if the kernel gives an item and there is no hash of it.
const HELD: &str = "there is a hash of every item that the kernel holds";

/// [`Seen`]'s reads of the kernel's declarations, each listed for the cache, without a table.
#[derive(Clone, Copy)]
pub(crate) struct Items<'a> {
    globals: &'a Globals,
    rec: &'a Recorder,
    /// where the hashes of `globals`' items are kept ([`Table::digests`])
    digests: &'a antt_text::digest::Digests,
}

impl<'a> Items<'a> {
    /// `rec`: as for [`Seen::new`].
    pub(crate) fn new(
        globals: &'a Globals,
        rec: &'a Recorder,
        digests: &'a antt_text::digest::Digests,
    ) -> Items<'a> {
        Items {
            globals,
            rec,
            digests,
        }
    }

    fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
        let d = self.globals.data(id)?;
        let hash = || self.digests.of(self.globals).data_hash(id).expect(HELD);
        self.rec.item(&d.sorts[0].name, ReadKind::Iface, hash);
        Some(d)
    }

    fn record_read(&self, id: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
        let r = self.globals.record(id)?;
        let hash = || self.digests.of(self.globals).record_hash(id).expect(HELD);
        self.rec.item(&r.name, ReadKind::Iface, hash);
        Some(r)
    }

    fn def_read(&self, id: DefId) -> Option<DefIface<'a>> {
        let d = self.globals.def(id)?;
        let iface_hash = || self.digests.of(self.globals).iface_hash(id).expect(HELD);
        self.rec.item(&d.name, ReadKind::Iface, iface_hash);
        Some(DefIface {
            name: &d.name,
            level_params: d.level_params,
            ty: d.ty,
        })
    }
}

/// The definitions for which an enabled native extension answers at literals. That is fixed by the build and by the extensions enabled.
pub(crate) fn native_ops(globals: &Globals) -> Vec<DefId> {
    (globals.natives().iter())
        .filter_map(|(_, ext)| ext.scalar())
        .flat_map(|scalar| scalar.ops().iter().filter_map(|op| globals.lookup(op)))
        .collect()
}

/// The proof fields of the data types that carry an enabled extension's literals (`antt_terms::native::Field::Proof`): the
/// declaration, the constructor's place in it, the field's place. Fixed as [`native_ops`] is.
pub(crate) fn native_proof_fields(globals: &Globals) -> Vec<(DataId, u32, u32)> {
    use antt_terms::{globals::DataName, native::Field};
    let mut out = Vec::new();
    for scalar in (globals.natives().iter()).filter_map(|(_, ext)| ext.scalar()) {
        let Some(DataName::Sort(sort)) = globals.lookup_data(scalar.sort()) else {
            continue;
        };
        for (con, fields) in (0..).zip(scalar.shape()) {
            let proofs = (0..).zip(*fields).filter(|(_, f)| **f == Field::Proof);
            out.extend(proofs.map(|(k, _)| (sort.data, con, k)));
        }
    }
    out
}

/// [`native_ops`] and [`native_proof_fields`].
pub(crate) type OfNatives = (Vec<DefId>, Vec<(DataId, u32, u32)>);

impl<'a> Seen<'a> {
    pub(crate) fn items(&self) -> Items<'a> {
        Items::new(self.globals, self.rec, self.table.digests())
    }

    /// For the session, which holds all three. `rec` must be the recorder of the group that is about
    /// to be elaborated: a read is listed there and nowhere else.
    pub fn new(table: &'a Table, globals: &'a Globals, rec: &'a Recorder) -> Seen<'a> {
        Seen {
            table,
            globals,
            rec,
            callers_stack: None,
            by_the_header_alone: false,
        }
    }

    /// For the core's looks, each of which lists its own read.
    pub(crate) fn parts(&self) -> (&'a Table, &'a Globals, &'a Recorder) {
        (self.table, self.globals, self.rec)
    }

    /// Whether its looks are listed where those of `other` are.
    pub(crate) fn lists_as(self, other: Seen<'_>) -> bool {
        std::ptr::eq(self.rec, other.rec)
    }

    /// For a print that is only measured, and by whose length counted work goes: its copier knows no mount, folds nothing, and takes every module to be in reach.
    pub(crate) fn by_the_header_alone(self) -> Seen<'a> {
        Seen {
            by_the_header_alone: true,
            ..self
        }
    }

    /// For an answer that is made when the check is over, perhaps on another thread than the one that checked: `stack`, the calling thread's budget, is what
    /// [`Seen::stack`] gives. The kernel's own was measured on the thread that checked, and may be asked on no other.
    pub fn on_the_stack_of(self, stack: antt_terms::StackBudget) -> Seen<'a> {
        Seen {
            callers_stack: Some(stack),
            ..self
        }
    }

    /// `work`, handed this with the recorder for a refusal's words: what it asks of the tables is a read of a refusal that is kept, and of no group that a later run admits. (What the kernel reads
    /// meanwhile stays in the task's trace.)
    #[expect(
        clippy::disallowed_methods,
        reason = "the looks are noted apart, for the refusal alone"
    )]
    pub(crate) fn for_a_refusal_alone<R>(self, work: impl FnOnce(Seen<'a>) -> R) -> R {
        let rec = self.rec.for_words();
        (self.table).with_the_watch_set_aside(|| work(Seen { rec, ..self }))
    }

    /// Runs `work`, and leaves the supposed `use` lines as they were ([`super::Supposed`]).
    pub(super) fn supposing_apart<R>(&self, work: impl FnOnce() -> R) -> R {
        struct PutBack<'t>(&'t Table, super::Supposing);
        impl Drop for PutBack<'_> {
            fn drop(&mut self) {
                *self.0.supposed() = std::mem::take(&mut self.1);
            }
        }
        let kept = std::mem::take(&mut *self.table.supposed());
        let _back = PutBack(self.table, kept);
        work()
    }

    /// Whether the session holds the item that `form`, a node of a term in hand, names, if any. No read.
    pub(super) fn holds_what_it_names(&self, form: antt_terms::syntax::Tm) -> bool {
        use antt_terms::syntax::Tm;
        match form {
            Tm::Def(d, _) | Tm::CofSym(d) => self.globals.def(d).is_some(),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => self.globals.data(s.data).is_some(),
            Tm::Con(c, _) | Tm::PathCon(c, _) => self.globals.data(c.data).is_some(),
            Tm::RecordTy(r, _) => self.globals.record(r).is_some(),
            _ => true,
        }
    }

    /// The row of `item`. Lists a read of it.
    pub(super) fn row_of(&self, item: antt_text::copy::Referent) -> Option<GlobalId> {
        (self.table.row_of_item(item)).inspect(|g| _ = self.row(*g))
    }

    /// The row of a name, as far as its hash covers it ([`Row`]). Notes the look
    /// ([`Recorder::looked_at`]): when the group ends it becomes a scope-level read, unless the row is
    /// the group's own or compiled into antt.
    ///
    /// # Panics
    /// As [`Table::get`] does.
    #[track_caller]
    pub fn row(&self, g: GlobalId) -> Row<'a> {
        let row = self.table.get(g);
        self.rec.looked_at(g);
        Row::of(row)
    }

    /// What a name of `gl` that passes `passes` stands applied to, in a context of `depth` entries inside `blocks`, where the level parameters have `bounds`: levels and terms. `Ok(None)`: the item takes nothing of it, or a level is not given or too large.
    /// `Err`: the row of a line that was not admitted, or that is no such line.
    pub(crate) fn passed<S: super::termmap::Steps>(
        &self,
        s: &mut S,
        (gl, passes): (&Row<'_>, &crate::ast::Passes),
        (blocks, bounds, depth): (&super::ModulePrefix, &antt_text::copy::LevelBounds, u32),
    ) -> Result<Option<Passed>, GlobalId> {
        use super::termmap::{at_levels, instantiate};
        use antt_terms::level::{Level, LevelParam};
        use antt_terms::syntax::{Ix, Tm};
        use antt_text::show::Step;
        let (ts, mut so_far) = (self.terms(), None::<Passed>);
        // (a host may pass a parameter without its bound)
        for step in crate::ast::over_bounds(passes, bounds).fewest() {
            let line = match step {
                Step::Levels(these) => {
                    let these = crate::ast::Passes::new(these.clone());
                    let given = so_far.map(|it| it.0.into_iter().map(Some).collect());
                    let these = given.map_or(these.clone(), |given| {
                        these.at((0, 0), &crate::ast::Passes::new(given))
                    });
                    let Some(levels) = these.levels().iter().cloned().collect() else {
                        return Ok(None);
                    };
                    so_far = Some((levels, Vec::new()));
                    continue;
                }
                Step::Terms(line) => GlobalId(*line),
                Step::Let(_, row) => return Err(GlobalId(*row)),
                // (a module with such names declares nothing)
                Step::Same => return Ok(None),
            };
            let row = self.row(line);
            // (the nearest line stands in blocks around the place, or in none)
            let (levels, terms) = so_far.unwrap_or_else(|| {
                let (levels, terms) = row.module.shared_with(blocks).unwrap_or((0, 0));
                let variable = |k| ts.add(Tm::Var(Ix(depth - 1 - k)));
                (
                    Vec::from_iter((0..levels).map(|k| Level::param(LevelParam(k), 0))),
                    Vec::from_iter((0..terms.min(depth)).map(variable)),
                )
            });
            let body = match row.kernel {
                KernelRef::Def(d) => self.def_body_read(d).and_then(|body| body.term()),
                _ => None,
            };
            let mut body = body.ok_or(line)?;
            // (it may stand in a block further out than the one that was applied)
            let takes = (row.level_names.len(), row.module.parameters() as usize);
            let small = |it: &&[Level]| it.iter().all(Level::is_small);
            let (Some(levels), Some(terms)) =
                (levels.get(..takes.0).filter(small), terms.get(..takes.1))
            else {
                return Ok(None);
            };
            for _ in terms {
                let (Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under)) = ts.get(body)
                else {
                    return Err(line);
                };
                body = under;
            }
            // TODO: along a written path of modules, and through sets of sets, terms that name two of the step before still double
            let mut given = Vec::new();
            while let Tm::App(f, u) = ts.get(body) {
                let u = at_levels(ts, s, u, levels);
                given.push(instantiate(ts, s, u, terms));
                body = f;
            }
            given.reverse();
            let Tm::Def(_, at) = ts.get(at_levels(ts, s, body, levels)) else {
                return Err(line);
            };
            let at = (0..at.len()).map(|k| ts.level_arg(at, k));
            so_far = Some((at.collect(), given));
        }
        let mut passed = so_far.filter(|it| {
            let (levels, terms) = (it.0.len() as u32, it.1.len() as u32);
            (gl.module.lines_may_give())
                .any(|may| may.0 == levels && (!passes.gives_terms() || may.1 == terms))
        });
        // (a join that is too large is refused where the levels are used)
        if let Some(it) = &mut passed {
            _ = antt_text::copy::at_their_bounds(gl.level_bounds, &mut it.0);
        }
        Ok(passed)
    }

    /// How many parameters of the blocks of `gl` the lines give, if they give terms.
    pub(crate) fn terms_given(&self, gl: &Row<'_>, passes: &crate::ast::Passes) -> Option<u32> {
        use antt_terms::syntax::Tm;
        use antt_text::show::Step;
        passes.gives_terms().then_some(())?;
        let mut may = gl.module.lines_may_give().map(|it| it.1);
        let least = may.next().unwrap_or(0);
        let listed = |line| {
            let KernelRef::Def(d) = self.row(GlobalId(line)).kernel else {
                return None;
            };
            let (ts, mut body, mut terms) = (self.terms(), self.def_body_read(d)?.term()?, 0);
            loop {
                match ts.get(body) {
                    Tm::Lam(_, t) | Tm::ILam(_, t) | Tm::CLam(_, t) if terms == 0 => body = t,
                    Tm::App(f, _) => (body, terms) = (f, terms + 1),
                    _ => return Some(terms),
                }
            }
        };
        Some(match *passes.fewest() {
            [.., Step::Terms(line)] if may.any(|it| it != least) => listed(line).unwrap_or(least),
            [Step::Let(_, row)] => self.row(GlobalId(row)).module.parameters(),
            _ => least,
        })
    }

    /// How many of a context's first entries the terms of [`Self::passed`] may name: the parameters of the blocks in which the nearest line stands.
    pub(crate) fn passed_over(&self, passes: &crate::ast::Passes) -> u32 {
        match passes.fewest().first() {
            Some(antt_text::show::Step::Terms(line)) => {
                self.row(GlobalId(*line)).module.parameters()
            }
            _ => 0,
        }
    }

    /// A look-up goes through the instances in scope.
    pub(crate) fn instances_are_read(&self, read: crate::records::Read) {
        self.rec.instances(read);
    }

    /// The code behind a tactic's row, by the number that the row holds. It lists nothing: whoever has the number has looked
    /// at the row, whose hash holds what stands for the code ([`Table::enter_tactic`]).
    pub fn tactic(&self, number: u32) -> std::sync::Arc<dyn crate::tactic::Tactic> {
        std::sync::Arc::clone(self.table.tactic(number))
    }

    /// What the row stands for in the kernel: which item, of what kind, or that it was not admitted.
    #[track_caller]
    pub fn kernel_of(&self, g: GlobalId) -> KernelRef {
        self.row(g).kernel
    }

    /// The first row, in table order, that stands for one of `wanted` in the kernel; the look at it is
    /// noted as [`Seen::row`]'s is. A MISS tells the caller something too (that a data type has no third
    /// constructor, say), so it lists an interface read of each declaration that `wanted` points into.
    /// (Pass the forms of ONE item: on a hit the other forms' misses list nothing.)
    #[track_caller]
    pub fn row_of_kernel(&self, wanted: &[KernelRef]) -> Option<Row<'a>> {
        self.number_of_the_row(wanted).map(|g| self.row(g))
    }

    /// [`Seen::row_of_kernel`], by its number.
    #[track_caller]
    pub(crate) fn number_of_the_row(&self, wanted: &[KernelRef]) -> Option<GlobalId> {
        let Some((id, _)) = self.table.row_that_is(wanted) else {
            for w in wanted {
                match *w {
                    KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                        let _ = self.def_read(d);
                    }
                    KernelRef::Sort(s) => drop(self.data_read(s.data)),
                    KernelRef::Con(c) => drop(self.data_read(c.data)),
                    KernelRef::Record(r) => drop(self.record_read(r)),
                    KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => {}
                    KernelRef::Waiting(_) => unreachable!("asked for an item that is in hand"),
                }
            }
            return None;
        };
        self.rec.looked_at(id);
        Some(id)
    }

    /// [`Seen::field_is_hidden`] of the field so labeled.
    pub(crate) fn label_is_hidden(&self, id: RecordId, label: antt_terms::syntax::Name) -> bool {
        let fields = self.record_read(id).expect("admitted").fields;
        (0..fields.len())
            .any(|k| self.terms().field(fields, k).0 == label && self.field_is_hidden(id, k))
    }

    /// [`super::shows::Elab::field_is_hidden`].
    pub(crate) fn field_is_hidden(&self, id: RecordId, k: usize) -> bool {
        let field = (self.field_row(id, k as u32)).expect("a record in view has its fields' rows");
        let crate::scope::GlobalKind::Field {
            record,
            public: false,
            ..
        } = self.row(field).kind
        else {
            return false;
        };
        !self.is_at_the_home_of(id, record)
    }

    /// Whether the module being checked is that of the record `id`, whose row is `record`, or below it.
    fn is_at_the_home_of(&self, id: RecordId, record: GlobalId) -> bool {
        let (whole, own) = (self.record_read(id), self.row(record));
        whole.is_some_and(|decl| super::at_home(&decl.name, own.name, self.prefix()))
    }

    /// If the declared record `id` opens its field `k`: whether the text being checked looks through that. Notes a look at the field's row.
    pub fn field_is_opened(&self, id: RecordId, k: usize) -> Option<bool> {
        match self.row(self.field_row(id, k as u32)?).kind {
            crate::scope::GlobalKind::Field { record, opened, .. } => {
                opened.map(|public| public || self.is_at_the_home_of(id, record))
            }
            _ => None,
        }
    }

    /// What the `open` line under the field `k` of `id` lists ([`super::Global::lends`]).
    pub fn lends(&self, id: RecordId, k: usize) -> &'a [super::Listed] {
        (self.field_row(id, k as u32)).map_or(&[], |field| self.row(field).lends)
    }

    /// Whether the text being checked looks through the field `k` of `id`: for the label `wanted` under its own name, or with none for every name.
    pub fn looks_through(&self, id: RecordId, k: usize, wanted: Option<&str>) -> bool {
        self.field_is_opened(id, k) == Some(true) && {
            let only = self.lends(id, k);
            only.is_empty()
                || (only.iter()).any(|l| Some(&*l.name) == wanted && l.way == [&*l.name])
        }
    }

    /// The table id of a record's `k`-th field (its projection function `R.f`); `None` if it has no such
    /// field. Lists an interface read of the record, whose hash covers its fields. For the row itself:
    /// [`Seen::row`].
    pub fn field_row(&self, record: RecordId, k: u32) -> Option<GlobalId> {
        self.record_read(record)?;
        (self.table).listed_by_now(*self.table.field((record, k))?)
    }

    /// The directory of all admitted data declarations: of any data type, its
    /// constructors and their fields. Each question notes a look at the row that it asks about or finds,
    /// as [`Seen::row`] does; asked by a KERNEL id, a miss notes one at the row of the data type that the
    /// id points into.
    ///
    /// # Panics
    /// As `TableData::new` does.
    pub fn directory(&self) -> crate::directory::TableData<'a> {
        crate::directory::TableData::new(self.table, self.rec)
    }

    /// `Globals::data`, listing a read of the declaration's INTERFACE (crate::incr:
    /// `Globals::data/record/def` are not the evaluator's RECORDED accessors, so a task's own trace
    /// does not see these reads).
    pub fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
        self.items().data_read(id)
    }

    /// `Globals::record`, listing an interface read (as [`Seen::data_read`]).
    pub fn record_read(&self, id: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
        self.items().record_read(id)
    }

    /// A definition's interface, listing an INTERFACE read.
    pub fn def_read(&self, id: DefId) -> Option<DefIface<'a>> {
        self.items().def_read(id)
    }

    /// [`Self::def_read`], if `id` is the constant of an `unfold … in`. No read otherwise: a name alone, of an item in a term or value that the task has in hand.
    pub(crate) fn form_read(&self, id: DefId) -> Option<DefIface<'a>> {
        (self.globals.def(id)).filter(|it| antt_text::names::names_a_form(&it.name))?;
        self.def_read(id)
    }

    /// The definition of that name. No read: the name is to come from a print that shows the definition, or from a symbol that the task has read, which enters a session with its definitions.
    pub(crate) fn definition_met(&self, whole: &str) -> Option<DefId> {
        self.globals.lookup(whole)
    }

    /// The declared name of `id`, if that is a definition that was admitted without its body, since it or its `mutual` block has holes
    /// ([`crate::elab::Shared::assumed`]). Lists a BODY read whatever the answer, since a yes changes when the holes are filled and a no when a hole is put in. `None` for an axiom,
    /// which its row tells from a hole.
    pub(crate) fn stands_by_its_signature(&self, id: DefId) -> Option<&'a str> {
        self.def_body_read(id)?;
        let (_, name) = self.table.assumed_as(id.0)?;
        (!(self.is_an_axiom(id) || self.table.is_an_axiom(id.0))).then_some(name)
    }

    /// If this is a read of the body of a definition that has none: a look at its row.
    pub(crate) fn tells_a_hole_from_an_axiom(&self, read: &antt_terms::trace::Read) {
        use antt_terms::{globals::ItemRef, trace::ReadKind};
        if let (ReadKind::Body, ItemRef::Def(d)) = (read.kind, read.item())
            && self.table.assumed_as(d.0).is_some()
        {
            self.is_an_axiom(d);
        }
    }

    /// Whether `id` stands by its signature since it was refused. (No read: only the words of a refusal hang on it.)
    pub(crate) fn stands_in_refused(&self, id: DefId) -> bool {
        (self.table.assumed_as(id.0)).is_some_and(|(prefix, name)| {
            let whole = format!("{}{name}", prefix.as_deref().unwrap_or_default());
            self.table.refused_bodies().contains(&whole)
        })
    }

    /// Whether a definition of this module, or of one that it reaches, stands by its signature ([`Self::stands_by_its_signature`]): in a run with no holes, none does. No read is
    /// listed. Whoever goes on to name one asks of that one, which lists the read; and a comparison can only be stuck on one whose body it has asked for.
    pub(crate) fn something_stands_by_its_signature(&self) -> bool {
        let own_alone = self.table.reaches_a_hole == Some(false);
        (self.table.all_assumed()).any(|(d, (prefix, _))| {
            !self.table.is_an_axiom(*d)
                && self
                    .table
                    .had_come(antt_terms::globals::ItemRef::Def(DefId(*d)))
                && (!own_alone || prefix.as_deref() == Some(&*self.table.home.prefix))
        })
    }

    /// Whether `id` is an axiom: its row says so ([`crate::elab::Global::axiom`]). Notes a look at the row, whose hash pins the answer either way.
    /// (No hash of the kernel's item would: an `abbrev` that becomes an axiom keeps its interface, and a declaration with holes that becomes one
    /// keeps its body's hash too.) A definition with no row is none.
    pub(crate) fn is_an_axiom(&self, id: DefId) -> bool {
        (self.table.row_of_definition(id)).is_some_and(|g| self.row(g).axiom)
    }

    /// The module that declares `id`, and its own name. Of a definition with no row: no module, and its whole name.
    pub(crate) fn where_a_definition_is_declared(&self, id: DefId) -> (String, String) {
        let whole = self.def_read(id).expect("admitted").name;
        let own = (self.table.row_of_definition(id)).map(|g| self.row(g).name);
        match own.and_then(|own| Some((whole.strip_suffix(own)?, own))) {
            Some((home, own)) => (home.trim_end_matches('.').to_string(), own.to_string()),
            None => (String::new(), whole.to_string()),
        }
    }

    /// A definition's body, listing a BODY read (and the interface's).
    pub fn def_body_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
        let d = self.globals.def(id)?;
        let hashes = || self.table.hashes(self.globals);
        let iface_hash = || hashes().iface_hash(id).expect(HELD);
        let body_hash = || hashes().body_hash(id).expect(HELD);
        self.rec.item(&d.name, ReadKind::Iface, iface_hash);
        self.rec.item(&d.name, ReadKind::Body, body_hash);
        // (looked at again: a body that has come since is the one that was hashed)
        Some(&self.globals.def(id)?.body)
    }

    /// Whether `whole` is a data type's name followed by `then`, which no text can declare. No read: a data type is there before what is derived for it.
    pub(crate) fn is_a_data_types(&self, whole: &str, then: &str) -> bool {
        let named = (whole.strip_suffix(then)).and_then(|it| self.globals.lookup_data(it));
        matches!(named, Some(antt_terms::globals::DataName::Sort(_)))
    }

    /// Whether the body of `d`, with the parts that antt has made definitions of their own, holds a recursion: a case of an eliminator uses a hypothesis, or a data type's
    /// `rec_below` is called. `read`: the bodies that may be looked at. It gives up after `looks` nodes, which it counts down.
    pub(crate) fn recurses(
        &self,
        d: DefId,
        read: &crate::hash::Set<DefId>,
        looks: &std::cell::Cell<usize>,
    ) -> bool {
        use antt_terms::data::FieldKind;
        use antt_terms::syntax::{Ix, Tm};
        let (ts, mut found) = (self.terms(), false);
        let look = |n| looks.replace(looks.get().saturating_sub(n)) > 0;
        let body = |d| read.contains(&d).then(|| self.def_body_read(d)?.held())?;
        let names_its_variable = |t| {
            let (mut work, mut met) = (vec![(t, 0)], crate::hash::Set::<_>::default());
            while let Some((t, i)) = work.pop().filter(|_| look(1)) {
                if ts.get(t) == Tm::Var(Ix(i)) {
                    return true;
                }
                if met.insert((t, i)) {
                    ts.push_children_under(t, i, &mut work);
                }
            }
            false
        };
        let uses_a_hypothesis = |mut head: TmId, mut case: TmId| -> Option<()> {
            // (no further than 256 arguments, or a long spine would cost its square)
            let mut before = 0_usize;
            while let (Tm::App(f, _), ..256) = (ts.get(head), before) {
                (head, before) = (f, before + 1);
            }
            look(before);
            let Tm::Elim(of, _) = ts.get(head) else {
                return None;
            };
            let data = self.data_read(of.data)?;
            let k = before.checked_sub(data.params.len() + data.sorts.len())?;
            let con = data.cons.iter().find(|it| it.method_index as usize == k)?;
            let beneath = |t| match ts.get(t) {
                Tm::Lam(_, under) => Some(under),
                _ => None,
            };
            // (a case may be a definition of its own)
            let (shared, given) = spine_of(ts, case);
            look(given.len() + data.cons.len());
            if let Tm::Def(it, _) = ts.get(shared) {
                case = given.iter().try_fold(body(it)?, |t, _| beneath(t))?;
            }
            for kind in &con.kinds {
                case = beneath(case)?;
                if let FieldKind::Rec { .. } = kind {
                    case = beneath(case)?;
                    if names_its_variable(case) {
                        return Some(());
                    }
                }
            }
            None
        };
        let (mut parts, mut met) = (vec![d], crate::hash::Set::<_>::from_iter([d]));
        while let Some(part) = parts.pop().filter(|_| !found && look(1)) {
            ts.for_each_reachable(body(part).as_slice(), |_, node| match node {
                _ if found || !look(1) => {}
                Tm::App(f, case) => found = uses_a_hypothesis(f, case).is_some(),
                Tm::Def(e, _) if read.contains(&e) && met.insert(e) => {
                    let name = self.def_read(e).map_or("", |it| it.name);
                    found = self.is_a_data_types(name, ".rec_below");
                    parts.extend(is_a_part(name).then_some(e));
                }
                _ => {}
            });
        }
        found
    }

    /// A definition's body, listing a BODY read and no other: for whoever looks at the body and at nothing of the interface. (Of a definition that
    /// has no body, a sealed one above all, such a read holds for as long as it has none: it does not go by what is sealed.)
    pub fn def_body_alone_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
        let d = self.globals.def(id)?;
        let body_hash = || self.table.hashes(self.globals).body_hash(id).expect(HELD);
        self.rec.item(&d.name, ReadKind::Body, body_hash);
        // (looked at again: a body that has come since is the one that was hashed)
        Some(&self.globals.def(id)?.body)
    }

    /// The derived-definition table entry of sort `s` (`Table::derived`). Lists an interface read of its declaration, and notes a look at the SORT's row, as
    /// [`Seen::row`] does, whether or not there is an entry. The row's hash covers each field of the entry, and tells a missing entry from a present one
    /// (`crate::incr::row`). The declaration's hash does neither: which positions count as dependent goes by conversion, which unfolds
    /// `abbrev`s that the declaration only names, and an entry whose definitions were refused at a limit is missing.
    pub fn derived_read(&self, s: SortRef) -> Option<derived::SortDerived> {
        self.data_read(s.data)?;
        if let Some(row) = (self.table).row_of_item(antt_text::copy::Referent::Sort(s)) {
            self.rec.looked_at(row);
        }
        self.table.derived_for_sort((s.data.0, s.sort)).cloned()
    }

    /// Whether a kernel item of exactly that name exists; the question is listed with its answer.
    pub fn name_taken(&self, name: &str) -> bool {
        self.rec.name_taken((self.table, self.globals), name)
    }

    /// The whole name of the module's own item that `name` can mean at the place: of the nearest named block around it that has one, else of the module. Each question is listed.
    pub(crate) fn own_item_named(&self, name: &str) -> Option<String> {
        let home = Some(&self.table.home).filter(|it| !it.prefix.is_empty())?;
        let all = home.ways.paths_around();
        (all.map(|path| format!("{}{path}{name}", home.prefix))).find(|it| self.name_taken(it))
    }

    /// [`Table::bound_in_the_group`]. No read is listed: the answer follows from the group's own text and the blocks around it, which are in the record's key.
    pub(crate) fn the_group_binds(&self, name: &str) -> bool {
        self.table.bound_in_the_group(name)
    }

    /// Whether the group binds `name`, or a pattern of it has that label: no name that the display makes is spelled so.
    pub(crate) fn the_group_binds_or_labels(&self, name: &str) -> bool {
        (self.table).the_group_binds(|all| all.names.contains(name) || all.labels.contains(name))
    }

    /// Whether, somewhere in the declaration at `place`, the bare name `name` means something of the declaration's own: a variable that its group
    /// binds anywhere ([`Table::bound_in_the_group`]), the declaration in hand, a constructor of it or a sibling of its `mutual` block, a `where`-bound function, or a
    /// field that an `open` line above it brings, or an operator of the blocks around it. No read is listed: all of it follows from the group's own text, the blocks around it and
    /// the `open` lines above it, which are in the record's key.
    pub(crate) fn means_something_of_the_declaration(
        &self,
        place: &super::Place,
        name: &str,
    ) -> bool {
        self.table.bound_in_the_group(name)
            || place.declared.iter().any(|d| **d == *name)
            || place.where_names.iter().any(|w| **w == *name)
            || (place.opened.iter().flat_map(|o| o.spellings())).any(|it| it == name)
    }

    /// Whether something nearer than the libraries is spelled `name` where a text of the declaration at `place` is shown, so that a whole
    /// name that begins so is hidden there, and is written behind `package.`: something of the declaration's own, an item of the
    /// module's, a name that the header brings, or a name of the prelude's, tactics included. The questions about the module and the header are listed
    /// with their answers. The prelude is compiled into antt: no read.
    pub(crate) fn hides_a_library(&self, place: &super::Place, name: &str) -> bool {
        let nearer = |name: &str| {
            self.means_something_of_the_declaration(place, name)
            || super::own_item_named(*self, name)
            // (the header's list always has `Prim`, the prelude's own qualifier, which hides nothing: an item that is brought under that word does, and a child)
            || match name == crate::session::PRIM_MODULE_NAME {
                true => [Of::AsAName, Of::AChild].iter().any(|of| self.header_says(*of, name)),
                false => self.header_brings(name),
            }
            || self.the_prelude_has(name)
            || crate::tactic::is_the_preludes(name)
            // (a line among named blocks may have brought it)
            || (self.table.home.ways.has_blocks() && self.header_says(Of::Declared, name))
        };
        nearer(name)
    }

    /// Whether the bare `name` of a definition is read otherwise before a dot in the declaration at `place`: it is being declared there, or a module has it too. The question
    /// about the module is listed with its answer.
    pub(crate) fn is_no_value_before_a_dot(&self, place: &super::Place, name: &str) -> bool {
        let a_module = |o: &crate::scope::OpenedHere| {
            o.name == name && matches!(o.head, crate::scope::OpenedFrom::UsedBehind(_))
        };
        (place.declared.iter().chain(place.where_names.iter())).any(|d| **d == *name)
            || place.opened.iter().any(a_module)
            || self.header_says(Of::AModule, name)
    }

    /// Whether the prelude, which is open in every file, has an item `name`. The prelude is compiled into antt: no read.
    pub fn the_prelude_has(&self, name: &str) -> bool {
        self.globals.name_taken(&format!("Prim.{name}"))
    }

    /// Whether a `use` line of the file's header brings `spelling`, or a declaration at or above the group in hand declares it, or it is the prelude's and the file declares it anywhere
    /// ([`Of::Brings`]); the question is listed with its answer.
    pub fn header_brings(&self, spelling: &str) -> bool {
        self.header_says(Of::Brings, spelling)
    }

    /// [`Table::header_says`]; the question is listed with its answer.
    pub fn header_says(&self, of: Of, word: &str) -> bool {
        self.rec.header_says_to_show(self.table, of, word)
    }

    /// Whether `name` is a part of the name of an operator that a `use` line of the file's header brings, that a declaration at or above the group in
    /// hand declares, or that the group binds in its own text: `x` under `◌x◌`. No binder can be written so. The question is listed with its
    /// answer. Or of one of the prelude's operators, which are in
    /// scope in every text: an item can be declared `¬`, and is then written `(¬)`. The prelude is compiled into antt: no read.
    pub fn names_a_part_of_an_operator(&self, name: &str) -> bool {
        super::PARTS_OF_THE_PRELUDES_OPERATORS.contains(&name) || self.header_says(Of::APart, name)
    }

    /// [`Self::names_a_part_of_an_operator`], or of an operator that an `open` line above the declaration at `place` brought, or that one of its `where` blocks
    /// declares. (Those lines and blocks are in the record's key: no read.)
    pub(crate) fn names_a_part_at(&self, place: &super::Place, name: &str) -> bool {
        self.names_a_part_of_an_operator(name)
            || a_part_among(place.opened.iter().filter_map(|o| o.spelling()), name)
            || a_part_among(place.where_names.iter().map(|w| &**w), name)
    }

    /// Whether `word`, a name of the prelude that antt writes bare, means something else in the module that is being checked: an item of its own,
    /// or one that a `use` line brings (`Copier::knowing_what_hides_the_prelude`). It also says yes where no header was read, but of `Path` and `cap`, the words of two forms, which were always bare there.
    /// What a "no" hangs on is listed as read. `blocks`: the `module _` blocks around the place for which the word is written; none for the file's top level.
    pub(crate) fn another_is_meant(&self, blocks: &super::ModulePrefix, word: &str) -> bool {
        match word {
            "Path" => self.another_path_is_meant(blocks),
            _ => {
                self.header_says(Of::InAPattern, word) | super::own_item_named(*self, word)
                    // (a header that was read has `Prim`)
                    || (word != "cap" && !self.header_brings(crate::session::PRIM_MODULE_NAME))
            }
        }
    }

    /// Whether the bare word `Path`, by which antt writes a type of paths that the kernel holds unfolded, means something else in the module
    /// that is being checked: an item of its own, or one that a `use` line brings (`Copier::knowing_what_hides_the_prelude`). Not a
    /// definition with no implicit position that unfolds everywhere to that very type, at whatever level, as a library's own `Path` does: the text then
    /// means the same. (One at a fixed level, `(A : Type 0) → …`, takes no type of another level, so it counts as something else.) But in a group
    /// that binds the word somewhere, whatever the header brings under it counts as something else, a library's own `Path` too: for the length
    /// of such a group the header's ways hold no start for the word, so what it denotes is not looked at. The print is then longer than it
    /// need be, and reads back.
    ///
    /// The word is judged at the place, inside `blocks`. A `Path` that was declared under some of them stands there at their own parameters and level parameters (spec
    /// §4.12): inside `module _ {ℓ} (A : Type ℓ)`, `abbrev Path : A → A → Type ℓ` takes no type. So if those blocks have any, it counts as something else there. What
    /// it would be without those parameters is not looked at. That "yes" lists the definition's row.
    ///
    /// What a "no" hangs on is listed as read: that the module has no such item and the header brings none; or the definition's row, its
    /// interface and its body, and of an imported one how the header lets it be written. A "yes" for what is no definition lists that item's declaration. A
    /// "yes" where the header's ways hold no start of the word for one item lists just that, whatever the cause ([`Of::AsOneItem`]).
    fn another_path_is_meant(&self, blocks: &super::ModulePrefix) -> bool {
        use antt_text::copy::Referent;
        let (word, home) = ("Path", &self.table.home);
        let whole: std::sync::Arc<str> = if let Some(own) = self.own_item_named(word) {
            own.into()
        // (Also where the group binds the word somewhere: outside that binder the header's item is meant, and under it the copier sees the variable.)
        } else if self.header_says(Of::InAPattern, word) {
            let brings = |start: &&antt_text::show::Start| !start.module && *start.text == *word;
            // (That question says yes with or without what took the word, so that the ways hold no start is a read of its own, [`Of::AsOneItem`],
            // whose doc lists the causes. Where they hold one, how the header lets its item be written is listed below, which goes by the ways too.)
            let Some(start) = home.ways.starts().find(brings) else {
                _ = self.header_says(Of::AsOneItem, word);
                return true;
            };
            self.written(&start.node);
            start.node.clone()
        } else {
            return false;
        };
        let Some(d) = self.definition_or_a_read_of_what_is(&whole) else {
            return true;
        };
        let at_the_blocks_own = (self.table.row_in_a_block(KernelRef::Def(d)))
            .and_then(|g| self.row(g).module.shared_with(blocks))
            .is_some_and(|shared| shared != (0, 0));
        if at_the_blocks_own {
            return true;
        }
        // (the kernel's λ has no mark for an implicit position: the row has)
        let explicit = (self.telescopes_read())(Referent::Def(d)).is_none();
        let at_any_level = self.def_read(d).is_some_and(|d| {
            antt_text::copy::takes_a_type_at_any_level(self.terms(), d.level_params, d.ty)
        });
        !(explicit
            && at_any_level
            && (self.def_body_read(d).and_then(|body| body.term()))
                .is_some_and(|body| antt_text::copy::is_the_type_of_paths(self.terms(), body)))
    }

    pub(crate) fn holds_the_clauses_of(&self, d: DefId) -> Option<DefId> {
        let name = Made::Clauses.below(self.def_read(d)?.name);
        self.name_taken(&name).then_some(())?;
        self.definition_or_a_read_of_what_is(&name)
    }

    /// The definition named `whole`, a name that is known to be taken. If a data type, a record or a constructor has the name, the interface
    /// of its declaration is listed as read, so that the question is put again once a definition has the name.
    #[expect(
        clippy::disallowed_methods,
        reason = "the caller lists that the name is taken, or how the header lets it be written; whatever has it is listed as read, here or by the caller"
    )]
    fn definition_or_a_read_of_what_is(&self, whole: &str) -> Option<DefId> {
        use antt_terms::globals::DataName;
        let found = self.table.lookup(self.globals, whole);
        if found.is_none() {
            let a_type = self.table.lookup_data(self.globals, whole);
            // (a record that has entered is not missed)
            if !matches!(a_type, Some(DataName::Record(_))) {
                self.table.was_not_found(whole);
            }
            match a_type {
                Some(DataName::Sort(sort)) => _ = self.data_read(sort.data),
                Some(DataName::Record(record)) => _ = self.record_read(record),
                None => (self.globals.cons_named(whole).iter())
                    .filter(|c| {
                        self.table
                            .had_come(antt_terms::globals::ItemRef::Data(c.data))
                    })
                    .for_each(|c| _ = self.data_read(c.data)),
            }
        }
        found
    }

    /// The data types of this module, of those that have come so far, that have a constructor `name`, by their whole names. Which they are is listed as read.
    #[expect(
        clippy::disallowed_methods,
        reason = "whether there is one, who shares its name, and each declaration are listed as read"
    )]
    pub(crate) fn types_with_the_constructor(&self, name: &str) -> Vec<std::sync::Arc<str>> {
        let all = (self.own_item_named(name)).map(|whole| self.globals.cons_named(&whole));
        let had = |c: &&antt_terms::syntax::ConRef| {
            (self.table).had_come(antt_terms::globals::ItemRef::Data(c.data))
        };
        let its_type = |c: &antt_terms::syntax::ConRef| {
            self.con_shares_its_name(*c);
            let data = self.data_read(c.data)?;
            Some(
                data.sorts[data.cons[c.con as usize].sort as usize]
                    .name
                    .clone(),
            )
        };
        (all.iter().flat_map(|all| all.iter()).filter(had))
            .filter_map(its_type)
            .collect()
    }

    /// [`Table::patterns_by_name`]. No read.
    #[expect(
        clippy::disallowed_methods,
        reason = "only the proposal of a missing case asks; no record keeps that refusal, and a line only while all that its module reaches is unchanged"
    )]
    pub(crate) fn patterns_by_name(&self) -> Vec<(String, GlobalId)> {
        self.table.patterns_by_name(self.globals)
    }

    /// `t` was printed into the group's report: lists, for each constructor that it mentions, who else
    /// has a constructor of that name, and a read of its declaration ([`Recorder::printed`]); and, for each item of another
    /// module that it mentions, how the file's header lets it be written: by a name that a line brings it under, behind a qualifier, or whole
    /// ([`Seen::written`]). Call it beside each print.
    pub fn printed(&self, t: TmId) {
        let hashes = self.table.hashes(self.globals);
        self.rec.printed(hashes, self.globals, &self.table.home, t);
    }

    /// Whether another constructor can be written as `c` is here: one of `c`'s whole name ([`Recorder::shares_its_name`]), or one with which it shares its name in this file ([`Self::shares_with_the_header`]). The answer is listed as read.
    pub(crate) fn con_shares_its_name(&self, c: antt_terms::syntax::ConRef) -> bool {
        self.rec.shares_its_name(self.globals, c)
            || (self.data_read(c.data)).is_some_and(|d| self.shares_with_the_header(&d.con(c).name))
    }

    /// [`antt_text::show::Home::shares_with_the_header`] of the constructor `name`. The answer is listed as read.
    pub(crate) fn shares_with_the_header(&self, name: &str) -> bool {
        self.rec.constructor_written(&self.table.home, name);
        self.table.home.shares_with_the_header(name)
    }

    /// `name` as [`antt_text::show::Home::written`] gives it. The question how the file's
    /// header lets it be written is listed with its answer, where that can change ([`Recorder::written`]).
    pub fn written<'n>(&self, name: &'n str) -> &'n str
    where
        'a: 'n,
    {
        self.rec.written(&self.table.home, name)
    }

    /// The whole name of the own item `name`, if a host's term of this group means something else by `name`. The question is listed as for [`Seen::written`].
    pub(crate) fn whole_where_taken(&self, name: &str) -> Option<String> {
        let home = &self.table.home;
        let whole = (home.ways.bear_on_own_items()).then(|| format!("{}{name}", home.prefix))?;
        let written = self.written(&whole);
        (written != name && written != antt_text::names::bare(name)).then_some(whole)
    }

    /// The ways to write `name` in this module other than its whole name, the best first ([`antt_text::show::Home::texts`]). The same question is
    /// listed as for [`Seen::written`], and its answer holds every way: so whoever goes through the texts needs no read of their own.
    pub fn texts<'n>(&self, name: &'n str) -> impl Iterator<Item = &'n str> + use<'n>
    where
        'a: 'n,
    {
        self.rec.written(&self.table.home, name);
        let (home, none): (&'n antt_text::show::Home, _) = (&self.table.home, self.has_no_names());
        home.texts(name).filter(move |_| !none)
    }

    /// [`antt_text::show::Home::texts_before_a_constructor`], with the question listed as for [`Seen::texts`].
    pub(crate) fn texts_before_a_constructor(
        &self,
        name: &str,
    ) -> impl Iterator<Item = &'a str> + use<'a> {
        self.rec.written(&self.table.home, name);
        let (home, none): (&'a antt_text::show::Home, _) = (&self.table.home, self.has_no_names());
        home.texts_before_a_constructor(name).filter(move |_| !none)
    }

    /// A name for `item` that a line in force at `place` has brought, and that nothing of the declaration hides.
    pub(crate) fn by_a_line(
        &self,
        place: &Place,
        item: antt_text::copy::Referent,
    ) -> Option<std::sync::Arc<str>> {
        let names = self.used_at(place)(item);
        (names.into_iter().map(|it| it.name)).find(|it| self.is_free_at(place, it))
    }

    /// A name for the definition `d`, of the whole name `whole`, that a line brought with exactly `passes`, and that nothing of the declaration hides.
    pub(crate) fn by_a_line_that_passes(
        &self,
        place: &Place,
        (d, whole): (DefId, &str),
        passes: &crate::ast::Passes,
    ) -> Option<std::sync::Arc<str>> {
        let home = &self.table.home;
        self.rec.written(home, whole);
        let of_the_header = home.ways.at_levels_to(whole);
        let of_the_header = of_the_header.map(|it| (it.0.text.clone(), it.1.clone()));
        let late = self.used_at(place)(antt_text::copy::Referent::Def(d)).into_iter();
        (of_the_header.chain(late.map(|it| (it.name, it.passes))))
            .find(|it| it.1 == *passes && self.is_free_at(place, &it.0))
            .map(|it| it.0)
    }

    fn is_free_at(&self, place: &Place, text: &str) -> bool {
        let first = antt_text::show::first_name(text);
        let mut declared = place.declared.iter().chain(place.where_names.iter());
        !self.the_group_binds(first) && !declared.any(|name| **name == *first)
    }

    /// Whether a test's display has put every name out of reach.
    fn has_no_names(&self) -> bool {
        #[cfg(test)]
        if matches!(DISPLAY.get(), Display::Mute | Display::OutOfReach) {
            return !self.by_the_header_alone;
        }
        false
    }

    /// Every way to write `item`, whose whole name is `whole`, in this module otherwise than whole, the best first ([`antt_text::show::Home::ways_to`]); and the byte of
    /// `whole` at which the item's own name begins, if that matters. [`Seen::texts`] is asked with a name alone. This is asked with the item, so it also knows the ways that
    /// go down from a module's start: `Q.T.Below`, `Z.K.x`. The same question is listed as for [`Seen::written`], and the look at the item's row is noted.
    pub(crate) fn ways_to(
        &self,
        item: antt_text::copy::Referent,
        whole: &str,
    ) -> (Vec<antt_text::show::Spelling>, Option<u32>) {
        let home = &self.table.home;
        self.rec.written(home, whole);
        let own = (home.ways.leads_down())
            .then(|| self.own_name_begins(item, whole))
            .flatten();
        (home.ways_to(whole, own), own)
    }

    /// Whether the operator whose whole name is `whole`, and which is written `bare`, is sure to be read in operator form in a text of the declaration at `place`: it can be
    /// so used everywhere in this module ([`antt_text::show::Home::in_operator_form`]), and nothing of the declaration's own gets in the way. Otherwise there may be
    /// no fixity for it there, so only its prefix form is sure to be read. Something gets in the way if a `where`-bound function of the declaration is spelled
    /// `bare`, which then means that function and not the item, or if a `where`-bound function, a name that an `open` line or the `module _` blocks
    /// brought, or a variable that the declaration's group binds is an operator that has one of its parts: two operators that share a part are read together
    /// (spec §2.4, R2). The table does not say where a group binds a variable, so one that it binds anywhere counts. The
    /// question that is listed is [`Seen::written`]'s, whose answer holds the module's half; the rest is in the record's key.
    pub(crate) fn in_operator_form_at(
        &self,
        place: &super::Place,
        whole: &str,
        bare: &str,
    ) -> bool {
        let nearer = || {
            (place.where_names.iter().map(|w| &**w))
                .chain(place.opened.iter().filter_map(|o| o.spelling()))
        };
        // (a nearer name that is spelled `bare` has its parts too)
        let shared = |p| a_part_among(nearer(), p) || self.table.a_part_bound_in_the_group(p);
        if super::parts_of(bare).any(shared) {
            return false;
        }
        self.rec.written(&self.table.home, whole);
        self.table.home.in_operator_form(whole)
    }

    /// Something here depended on HOW MUCH was left before the limit `which` ([`Recorder::limit_felt`]): the
    /// group gets no record.
    pub fn limit_felt(&self, which: super::error::Limit) {
        self.rec.limit_felt(which);
    }

    /// [`Self::limit_felt`] of the limit that ended a pass outside a task ([`super::termmap::outside_a_task`], whose error names it).
    fn felt(&self, met: &antt_text::refusal::Refusal) {
        use super::error::Limit;
        self.limit_felt(met.limit.map_or(Limit::Stack, Limit::of));
    }

    /// The session's term arena. No read: of another declaration a term holds only the id, and what an
    /// id names is learned only from the methods above, which list the read. (The arena does hold the session's history: which names and nodes were
    /// written first. Nothing stops code from looking at that.)
    pub fn terms(&self) -> &'a Terms {
        self.globals.terms()
    }

    /// A task's step limit. No read. It is in every RECORD's key, by its exact value. A checked file states it, and serves that value alone
    /// (`crate::artifact::Header`, the `limits` lines). Whoever lets something that is admitted hang on how much of it is left calls [`Self::limit_felt`].
    pub fn max_steps(&self) -> u64 {
        self.globals.limits().max_steps
    }

    /// [`crate::session::CheckOptions::parts_of_the_goal`]. No read: it is in every record's key.
    pub(crate) fn parts_of_the_goal(&self) -> &[crate::session::WantedArgument] {
        &self.table.parts_of_the_goal
    }

    /// [`crate::session::CheckOptions::types_within`]. No read: a group of which types are recorded has no record.
    pub(crate) fn types_within(&self) -> Option<crate::span::Span> {
        self.table.types_within
    }

    /// [`crate::session::CheckOptions::computed_types`]. No read, as above.
    pub(crate) fn computed_types(&self) -> bool {
        self.table.computed_types
    }

    /// [`crate::session::CheckOptions::normal_form_of`]. No read, as above.
    pub(crate) fn normal_form_of(&self) -> Option<crate::session::TermAsked> {
        self.table.normal_form_of
    }

    /// Whether [`crate::session::CheckOptions::heads`] is given. No read: that is in every record's key.
    pub(crate) fn heads_are_wanted(&self) -> bool {
        self.table.heads.is_some()
    }

    /// If the host names `d`, or the `abbrev` whose twin it is ([`crate::session::CheckOptions::heads`]): that definition, and the places of its parameters that a call of `d` lacks.
    pub(crate) fn named_by_the_host(&self, d: DefId) -> Option<(DefId, Vec<u32>)> {
        let h = self.whose_twin(d).unwrap_or(d);
        (self.table.heads?)(&self.globals.def(h)?.name).then_some(())?;
        if h == d {
            return Some((d, Vec::new()));
        }
        let wrapper = super::twin::wrapper_of(self.terms(), self.def_body_read(h)?.term()?)?;
        let lacks = (0..wrapper.lambdas).filter(|p| !wrapper.kept.contains(p));
        (wrapper.twin == d).then(|| (h, lacks.collect()))
    }

    /// The holes of the text of the top-level group that is being admitted ([`Table::holes_of_the_group`]). No read: it is of the group's own text, which is in its key.
    pub(crate) fn holes_of_the_group(&self) -> super::meta::HolesOfTheText {
        self.table.holes_of_the_group.clone()
    }

    /// The stack that a task may use. No read, and it is in NO key: how much is left depends on
    /// the thread. Ask it only in order to refuse at the limit, since such a refusal is not kept, or say [`Self::limit_felt`].
    pub fn stack(&self) -> antt_terms::StackBudget {
        (self.callers_stack).unwrap_or_else(|| self.globals.limits().stack)
    }

    /// The ids of the built-in prelude's items that the elaborator builds terms from; `None` while the
    /// prelude itself is checked. No read: the prelude is compiled into antt, and the build is in
    /// every key.
    pub fn prim(&self) -> Option<crate::session::Prim> {
        self.table.prim
    }

    /// Which native extension a data type is bound to. No read: that is fixed by the build and by the
    /// extensions enabled, and every key holds both.
    pub fn native_bindings(&self) -> &'a antt_terms::native::NativeBindings {
        self.globals.native_bindings()
    }

    /// [`OfNatives`]. No read, as for [`Seen::native_bindings`]. The answer is kept once every name is found, and used while all its items are visible:
    /// the prelude admits them before there is a second hand, and an id is issued once.
    pub(crate) fn natives(&self) -> OfNatives {
        let (globals, kept) = (self.globals, &self.table.common.natives);
        if let Some((ops, proofs)) = kept.get()
            && ops.iter().all(|d| globals.def(*d).is_some())
            && proofs.iter().all(|it| globals.data(it.0).is_some())
        {
            return (ops.clone(), proofs.clone());
        }
        let found = (native_ops(globals), native_proof_fields(globals));
        let enabled = globals.natives();
        let scalars = || (enabled.iter()).filter_map(|(_, ext)| ext.scalar());
        let a_proof = |f: &&_| **f == antt_terms::native::Field::Proof;
        let proofs = scalars().flat_map(|it| it.shape().iter().flat_map(|con| con.iter()));
        if found.0.len() == scalars().map(|it| it.ops().len()).sum::<usize>()
            && found.1.len() == proofs.filter(a_proof).count()
        {
            _ = kept.set(found.clone());
        }
        found
    }

    /// A printer over everything the kernel has admitted, on the task's stack budget ([`Seen::stack`]).
    /// It lists NOTHING: it reads the names of the
    /// items that a term mentions, and whether two constructors share a name. Call [`Seen::printed`]
    /// beside each print whose text may land in the group's report; each use says that it does, or why
    /// it need not (crates/antt-elab/clippy.toml).
    pub fn printer(&self) -> antt_text::print::Printer<'a> {
        antt_text::print::Printer::of(self.globals, self.stack())
            .for_texts_of_at_most(crate::report::GOAL_CAP)
    }

    /// [`Seen::printer`] for a term that is copied out to be printed later: it reads the same, and the
    /// shape of each constructor's declaration (a closed number is copied as a numeral). It lists
    /// only some of what it reads, so it wants [`Seen::printed`] beside each copy, also one that is dropped when a later run admits the declaration.
    pub fn copier(&self) -> antt_text::copy::Copier<'a> {
        let seen = *self;
        let room = std::rc::Rc::new(Unfolded::default());
        let (cases, mut home) = (room.clone(), self.table.home.clone());
        if self.by_the_header_alone {
            home.mounts = Default::default();
        }
        antt_text::copy::Copier::of(self.globals, self.stack())
            .for_texts_of_at_most(crate::report::GOAL_CAP)
            .writing_names(crate::names::written)
            .at_home(home)
            .keeping_a_count(self.count(&room))
            .unfolding_what_cannot_be_named(Box::new(move |t| seen.stands_for(t, &room)))
            .writing_out_the_cases_that_cannot_be_named(Box::new(move |t| seen.cases_of(t, &cases)))
            .marking_what_cannot_be_written(Box::new(move |item, whole| {
                seen.private_elsewhere(item, whole)
            }))
            .knowing_where_own_names_begin(Box::new(move |item, whole| {
                seen.own_name_begins(item, whole)
            }))
            .knowing_what_gave_way(Box::new(move |d| seen.gave_way(d)))
            .knowing_what_lies_out_of_reach(Box::new(once_a_name(move |whole| {
                seen.out_of_reach(whole)
            })))
    }

    /// How the item of the whole name `whole` is written where no shorter text for it can be and no path leads from this module to its own
    /// (`Copier::knowing_what_lies_out_of_reach`). `None`: by its whole name. The answer is listed, in the read of how the item is
    /// written ([`Seen::written`]).
    pub(crate) fn out_of_reach(&self, whole: &str) -> Option<antt_text::show::Spelling> {
        if self.by_the_header_alone {
            return None;
        } else if self.has_no_names() {
            return Some(antt_text::show::Spelling::OutOfReach([].into()));
        }
        let asked = self.table.as_asked(self.globals, whole);
        let way = self.table.out_of_reach(&asked);
        self.rec.written(&self.table.home, whole);
        self.rec.written(&self.table.home, &asked);
        self.rec.out_of_reach(&asked, way.as_ref());
        // (the path may begin in a library that is mounted)
        match &way {
            Some(antt_text::show::Spelling::Through(path)) => _ = self.written(path),
            Some(antt_text::show::Spelling::OutOfReach(ways)) => {
                ways.iter().for_each(|it| _ = self.written(&it.path()));
            }
            _ => {}
        }
        way
    }

    /// [`Table::printing_a_goal`]. No read.
    pub(crate) fn printing_a_goal(&self, hole: crate::span::Span) -> super::PrintingAGoal<'a> {
        self.table.printing_a_goal(hole)
    }

    /// `Copier::supposing_use_lines`'s question: yes for an item that stands in another module under one name, which nothing in the file's text or scope spells and no other print has taken. Not for an instance,
    /// nor in a record with a line `open f use *`.
    fn with_a_use_line(
        &self,
        item: antt_text::copy::Referent,
        whole: &str,
        path: &str,
    ) -> Option<Option<antt_text::show::Fixity>> {
        let name = &whole[self.own_name_begins(item, whole)? as usize..];
        path.rsplit_once('.').filter(|(_, last)| *last == name)?;
        self.brought_by_a_line(item, whole, name, &|| {
            let passed_on = self.passed_on_here(whole, name);
            let path = passed_on.as_deref().unwrap_or(path);
            self.table.supposed().now().takes(path)
        })
    }

    /// `Copier::supposing_use_lines`'s third question: as the first, if the levels name no parameter but the first `here`, and no other print has the line give others. Not for an operator under another name.
    fn with_an_applied_line(
        &self,
        (item, whole): (antt_text::copy::Referent, &str),
        way: &antt_text::show::Applying,
        at: antt_text::copy::AtLevels<'_>,
        here: u32,
    ) -> Option<Option<antt_text::show::Fixity>> {
        let name = way.rest.rsplit('.').next()?;
        // (an operator's fixity is known under its own name alone)
        let known = !antt_text::atoms::has_a_hole(name) || whole.ends_with(&format!(".{name}"));
        let in_view = at.levels.iter().all(|l| l.params_below(here));
        (known && in_view).then_some(())?;
        let levels = Vec::from_iter(at.levels.iter().map(at.shown)).join(", ");
        let module = self.by_the_mounts(&way.module);
        self.brought_by_a_line(item, whole, name, &|| {
            (self.table.supposed()).applies((&module, &way.rest), &levels)
        })
    }

    /// The fixity under which a line brings `item` as `name`, if one may and it `takes` the name.
    fn brought_by_a_line(
        &self,
        item: antt_text::copy::Referent,
        whole: &str,
        name: &str,
        takes: &dyn Fn() -> bool,
    ) -> Option<Option<antt_text::show::Fixity>> {
        let a_word = |word: &str| self.header_says(Of::AWord, word);
        // (a line that brought an instance would add a candidate to every look-up)
        let an_instance = match item {
            antt_text::copy::Referent::Def(d) => self.table.row_of_definition(d),
            _ => None,
        }
        .is_some_and(|g| self.row(g).instance);
        let free = !an_instance
            && !whole.starts_with(&*self.table.home.prefix)
            && a_word("")
            && !self.table.the_group_binds(|all| all.by_a_star)
            && !antt_text::atoms::atoms(name).any(a_word)
            && takes();
        let fixity = self.table.fixity_of(whole);
        if free && antt_text::atoms::has_a_hole(name) {
            // (so that the answer is listed)
            self.header_says(Of::AFixity, &format!("{whole} {fixity:?}"));
        }
        free.then_some(fixity)
    }

    /// `Copier::supposing_use_lines`'s second question. The line gives its module the levels at which the item is first met, if no arguments can tell all its levels, and the module declares
    /// it or a host's table says that it passes it on at those ([`crate::passes::Row::gives_its_levels`]). They must name no parameter but the first `here`, those of this file's `module` line.
    fn passed_by_its_line(
        &self,
        item: antt_text::copy::Referent,
        whole: &str,
        at: antt_text::copy::AtLevels<'_>,
        here: u32,
    ) -> Option<usize> {
        let row = self.table.row_of_item(item).map(|g| self.row(g));
        let takes = row.map_or(0, |row| row.module.levels_of_its_module()) as usize;
        let Some(given) = at.levels.get(..takes).filter(|it| !it.is_empty()) else {
            return Some(0);
        };
        let met = (given.iter().all(|l| l.params_below(here)))
            .then(|| Vec::from_iter(given.iter().map(at.shown)).join(", "));
        #[expect(
            clippy::disallowed_methods,
            reason = "no read holds it: a kept goal may keep a line that has gone stale"
        )]
        let way = self.table.way_that_gives_its_levels(whole);
        let path = self.by_the_mounts(way.as_deref().unwrap_or(whole));
        let settled = self.table.supposed().is_settled(&path);
        let wanted = !settled && (at.always_written)();
        match self.table.supposed().gives(&path, met.as_deref(), wanted) {
            None => Some(0),
            Some(those) => those.then_some(takes),
        }
    }

    /// [`super::Supposing::settled`]. No read.
    pub(super) fn lines_settled(&self) -> usize {
        self.table.supposed().settled()
    }

    /// [`super::Supposing::unsettles`]. No read.
    pub(super) fn unsettles_lines(&self, from: usize) -> bool {
        self.table.supposed().unsettles(from)
    }

    /// The path to the item `whole`, whose own name is `name`, through a module of the header that passes it on ([`Of::PassedOn`]). `None`: there is no such module, or no path leads to it.
    /// The answer is listed as read.
    fn passed_on_here(&self, whole: &str, name: &str) -> Option<String> {
        #[expect(clippy::disallowed_methods, reason = "listed on the next line")]
        let by = self.table.passes_on(whole);
        self.header_says(Of::PassedOn, &format!("{whole} {by}"));
        let path = (!by.is_empty()).then(|| format!("{by}.{name}"))?;
        (self.out_of_reach(&path).is_none()).then(|| self.by_the_mounts(&path).into_owned())
    }

    /// [`Table::module_of`], of an item that the asker holds. It lists no read: the read that brought the item fixes its whole name, and of that name the module is the longest beginning
    /// that is a module's name ([`super::around::Nodes::module_of`]). No module that comes or goes elsewhere can change that, so long as a module declares nothing that is spelled like a child
    /// module of its own, but for a definition, whose helpers are told by their names. It is for a datum of a message or a goal alone.
    pub(crate) fn module_of<'w>(&self, whole: &'w str) -> Option<&'w str> {
        self.table.module_of(whole)
    }

    /// [`super::around::Around::passed_on_by`], of an item of which [`Self::out_of_reach`] was asked: nothing more is listed.
    pub(crate) fn passed_on_by(&self, whole: &str) -> Option<String> {
        (self.table).passed_on_by(&self.table.as_asked(self.globals, whole))
    }

    /// [`Table::own_name_begins`]. `None`: no module's start serves the item, and it keeps its whole name. What is shown hangs on the row that the answer goes by:
    /// the look is noted.
    fn own_name_begins(&self, item: antt_text::copy::Referent, whole: &str) -> Option<u32> {
        (self.table).own_name_begins(self.globals, item, whole, |g| self.rec.looked_at(g))
    }

    /// Whether `item`, whose whole name is `whole`, is private to another module, so that no text of this module can name it
    /// (`Copier::marking_what_cannot_be_written`). What is shown then hangs on the row by which a text names the item: the look is noted.
    /// A function that a `where` block binds, `f.@where.g`, counts too: no text of any
    /// module can write such a name. That answer goes by the name alone, and no look is noted.
    fn private_elsewhere(&self, item: antt_text::copy::Referent, whole: &str) -> bool {
        // (no module is set while antt's built-in texts are checked)
        let own_prefix = &self.table.home.prefix;
        if own_prefix.is_empty() {
            return false;
        }
        if let antt_text::copy::Referent::Field(record, k) = item {
            return self.field_is_hidden(record, k as usize);
        }
        // (so too `f.@unfolding`, which holds a sealed definition's body)
        lifted_out(whole)
            || (self.table).named_by_a_row_that_is_private_elsewhere(
                self.globals,
                item,
                whole,
                |g| self.rec.looked_at(g),
            )
    }

    /// Whether antt made `d` and numbered it, `f.@3`: of a motive or a case, or of a solution that is worth sharing. No text can write such a name,
    /// and such a definition has no row.
    pub(crate) fn numbered_by_antt(&self, d: DefId) -> bool {
        self.table.row_of_definition(d).is_none()
            && (self.globals.def(d))
                .is_some_and(|def| antt_text::names::numbered_by_antt(&def.name))
    }

    /// `Some` if each of `terms` has at most as many nodes, written as a tree, as a goal's print has bytes ([`crate::report::GOAL_PRINT_CAP`]). What puts an
    /// argument under a binder walks it as a tree, and a term that is shown may be a graph that unfolds to a far
    /// larger tree. A call with a larger argument is shown as it stands. So is every call once the walk has measured all that it may
    /// ([`MOST_MEASURED`]).
    fn small_as_trees(&self, terms: &[TmId], room: &Unfolded) -> Option<()> {
        for t in terms {
            let most = room.to_measure()?.min(crate::report::GOAL_PRINT_CAP);
            // (a small term is not worth remembering: a pass is through it sooner than its nodes are entered in a table)
            let small = super::termmap::size_at_most(self.terms(), *t, WORTH_REMEMBERING.min(most));
            if let Some(size) = small {
                room.measured(size);
                continue;
            }
            let (its, visited) =
                super::termmap::measure(self.terms(), *t, &mut room.known.borrow_mut(), most);
            // (what was too large was walked as far as the bound; what this walk has measured before costs nothing)
            room.measured(visited);
            its.filter(|its| its.tree as usize <= crate::report::GOAL_PRINT_CAP)?;
        }
        Some(())
    }

    /// `body` beneath the λs at its head, `most` of them at the most, and how many those are. (A function with an `unfolding` line has cases that take a
    /// proof first, and so does a `where`-bound function under such a line.) The annotation of a typed binder, which is kept under its λ (spec §4.4), is
    /// passed with the λ: an argument is put in for the binder, and no text is left to show the annotation on. `None`: the stack gave out.
    fn beneath_its_binders(&self, mut body: TmId, most: usize) -> Option<(TmId, usize)> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        let mut taken = 0;
        while taken < most
            && let Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) = ts.get(body)
        {
            (body, taken) = (b, taken + 1);
            let past = super::termmap::outside_a_task(self.stack(), |s| {
                super::termmap::past_the_annotation(ts, s, body)
            });
            match past {
                Ok(under) => body = under.unwrap_or(body),
                // (so this print depends on the stack or arena left: `felt` records that)
                Err(met) => {
                    self.felt(&met);
                    return None;
                }
            }
        }
        Some((body, taken))
    }

    /// If `body` is that of a function by clauses, `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā`, and `given` arguments are fewer than `p̄` and `r̄` together: how many
    /// it lacks. `None` also where one that it lacks is bound by no plain λ: a dimension, a cofibration, a proof. (The kernel's λ does not say whether its argument is
    /// implicit. A function's implicit arguments stand in its leading telescope alone, so the type that is expected at the place has a plain Π for each.)
    fn arguments_that_its_clauses_lack(&self, body: TmId, given: usize) -> Option<usize> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        // (`taken` of the arguments go to `p̄`; the rest, if there are more than `p̄`, to `r̄`)
        let (mut inner, taken) = self.beneath_its_binders(body, given)?;
        // what is left of `p̄`
        let mut lacks = 0;
        while taken == given
            && let Tm::Lam(..) = ts.get(inner)
        {
            (inner, _) = self.beneath_its_binders(inner, 1)?;
            lacks += 1;
        }
        let Tm::Let(name, _, elim, under) = ts.get(inner) else {
            return None;
        };
        let lams =
            applies_its_let(ts, under).filter(|_| binds_what_clauses_compile_to(ts, name, elim))?;
        let lacks = (lacks + lams)
            .checked_sub(given - taken)
            .filter(|lacks| *lacks > 0)?;
        // (which of `r̄` are plain λs: η gives no other)
        let (mut plain, mut rest) = (Vec::new(), under);
        while let Tm::Lam(_, b) | Tm::ILam(_, b) = ts.get(rest) {
            plain.push(matches!(ts.get(rest), Tm::Lam(..)));
            rest = b;
        }
        (plain.iter().rev().take(lacks).all(|plain| *plain)).then_some(lacks)
    }

    /// The arguments of `t x̄` under `λ x̄`, where `t` has the arguments `args` and `x̄` are `lacks` variables: `args`, moved under those λs, and then the variables.
    fn with_the_variables_of_eta(
        &self,
        args: &[TmId],
        lacks: usize,
        room: &Unfolded,
    ) -> Option<Vec<TmId>> {
        use antt_terms::syntax::{Ix, Tm};
        let ts = self.terms();
        self.small_as_trees(args, room)?;
        let mut all = self.charged(room, |s, spare| {
            let moved = args
                .iter()
                .map(|a| super::termmap::shift_sparing(ts, s, *a, lacks as u32, spare));
            moved.collect::<Vec<_>>()
        })?;
        all.extend((0..lacks as u32).rev().map(|i| ts.add(Tm::Var(Ix(i)))));
        Some(all)
    }

    /// What `pass` answers, a pass over terms that puts arguments under binders. Each node that it visits is charged to the walk ([`MOST_MEASURED`]), and it does not enter
    /// what the walk knows to have no free variable ([`Unfolded::known`]). `None`: the walk may look at no more, which counts as room that gave out; or the stack
    /// or the arena gave out, and then what is shown goes by how much of those was left.
    fn charged<R>(
        &self,
        room: &Unfolded,
        pass: impl FnOnce(&mut super::termmap::Charged<'_>, super::termmap::Sparing<'_>) -> R,
    ) -> Option<R> {
        let spare = super::termmap::Sparing {
            known: &room.known.borrow(),
            left: &room.trees,
        };
        match super::termmap::outside_a_task_at_a_charge(self.stack(), spare, |s| pass(s, spare)) {
            Ok(Some(answer)) => Some(answer),
            Ok(None) => {
                room.fell_short.set(true);
                None
            }
            Err(met) => {
                self.felt(&met);
                None
            }
        }
    }

    /// The body of `d` at `levels`, applied to `given`, β-reduced on terms. The body is listed as read. `None`: it has none, an argument is
    /// too large ([`Self::small_as_trees`]), or the stack gave out.
    fn body_applied(
        &self,
        d: DefId,
        levels: antt_terms::syntax::LevelArgs,
        given: &[TmId],
        room: &Unfolded,
    ) -> Option<TmId> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        self.small_as_trees(given, room)?;
        let body = self.def_body_read(d)?.term()?;
        let body = room.copy(ts, body, body);
        let body = self.charged(room, |s, _| with_its_eliminators_put_in(ts, s, body))?;
        let (body, taken) = self.beneath_its_binders(body, given.len())?;
        let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        self.charged(room, |s, spare| {
            let body = super::termmap::at_levels(ts, s, body, &at);
            let meant = super::termmap::instantiate_sparing(ts, s, body, &given[..taken], spare);
            (given[taken..].iter()).fold(meant, |f, u| ts.add(Tm::App(f, *u)))
        })
    }

    /// If `t` is an eliminator applied whose motive or some case is a reference to a definition that antt made of it (`f.3 A`: the functions of a
    /// `mutual` block share such definitions, `antt_matches::sem::Sem::shared`): `t` with each such reference replaced by the
    /// definition's body at the level arguments, applied to the reference's arguments, β-reduced on terms
    /// (`Copier::writing_out_the_cases_that_cannot_be_named`). No text can write such a name, and the surface's own `elim` wants each case a λ.
    /// What is shown then hangs on those definitions' bodies and on how the items that they name are written: all are
    /// listed as read.
    fn cases_of(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        let spine = |t: TmId| {
            let (mut head, mut args) = (t, Vec::new());
            while let Tm::App(f, u) = ts.get(head) {
                args.push(u);
                head = f;
            }
            args.reverse();
            (head, args)
        };
        // (under no module's name a copy is what the plain printer prints, as for [`Self::stands_for`])
        if self.table.home.prefix.is_empty() {
            return None;
        }
        let (head, mut args) = spine(t);
        let Tm::Elim(sort, _) = ts.get(head) else {
            return None;
        };
        let data = self.data_read(sort.data)?;
        let own = data.params.len().min(args.len())..data.elim_shared().min(args.len());
        let mut written_out = false;
        for a in &mut args[own] {
            let (named, given) = spine(*a);
            let Tm::Def(d, levels) = ts.get(named) else {
                continue;
            };
            if !self.numbered_by_antt(d) {
                continue;
            }
            let meant = self.body_applied(d, levels, &given, room)?;
            (*a, written_out) = (meant, true);
        }
        if !written_out {
            return None;
        }
        let meant = args.into_iter().fold(head, |f, u| ts.add(Tm::App(f, u)));
        // (the bodies name items that `t` does not)
        self.printed(meant);
        Some(meant)
    }

    /// If the head of `t` is a definition that antt made and numbered ([`Self::numbered_by_antt`]), which no reader can write: its body, applied
    /// ([`Self::body_applied`]), whatever that body is.
    ///
    /// If the head of `t` is another module's private `abbrev`, which a reader of this module cannot write, or a `where`-bound function, which
    /// antt writes `f.@where.go` and no text can write so: its body at the level arguments, applied to the arguments of `t`, β-reduced on
    /// terms (`Copier::unfolding_what_cannot_be_named`). What unfolds everywhere is unfolded so, and a sealed definition whose name cannot
    /// be written, at a place where it unfolds ([`Self::what_holds_its_body`]). A λ is taken off
    /// for each argument. The λs that are then left over at the head are η-contracted if all of them can be (`λ p q. op p q` is `op`:
    /// [`Self::eta_contracted`]). A function by clauses comes to its eliminator at the arguments, which is written `elim x as (…) [ … ]`, or to its case where a
    /// constructor is eliminated ([`Self::case_taken`]). Except for a plain shorthand ([`Self::stands_for_within`]), the name keeps its mark
    /// - if what it comes to does not pass [`Self::can_be_written`]: a mark is not to give way to the kernel's form, nor to text that holds a mark;
    /// - if a function by clauses is given fewer arguments than its clauses take, and one that it lacks is a dimension, a cofibration or a proof. Else it is unfolded
    ///   under the λs that η gives ([`Self::arguments_that_its_clauses_lack`]);
    /// - if `room` gives out.
    ///
    /// The text of what it comes to need not fix its type, as the name did: it may be a λ, a tuple, a constructor. The copier sees to that. It
    /// takes no such term where antt synthesizes a type, and asks what an argument tells of the argument as it is shown
    /// (`antt_text::copy`'s `Walk::meant`, `Walk::with_its_arguments_as_shown`).
    ///
    /// What is shown then hangs on the definition's row and body, on the rows of the definitions that the body names, and on how the
    /// header lets the items in the body be written: all are listed as read.
    ///
    /// `room`: the bound on this walk's work ([`Unfolded`]). What a name stands for may name others that cannot be written, each of
    /// which may name two more: they all draw on the one count. A name that keeps its mark gives back the room that it drew.
    fn stands_for(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
        let work = || {
            let (meant, looked_through) = self.stands_for_within(t, room)?;
            room.tried.set(room.tried.get() || looked_through);
            Some(meant)
        };
        // (the value of a `let` of the last walk has a first walk's room)
        let bound = room.bound.borrow().iter().any(|(_, value)| *value == t);
        let left = room.left.get();
        if bound {
            room.left.set(room.whole.get());
        }
        let meant = room.paid_for(t).or_else(|| room.trying(work));
        if bound {
            room.left.set(left);
        }
        meant
    }

    /// `t` beneath a `let` for each of `marked`, which `copy` marks, and for each definition that no text can write and that their types and bodies name, except a plain shorthand, which is
    /// unfolded where it stands. The `let`s are as [`antt_text::copy::Binding`] says. Each definition is closed and unfolds here, so the term converts with `t`. `None`: one
    /// has no body to show, they have more nodes than the room has bytes, or `t` is too large.
    fn beneath_lets(
        &self,
        copy: &antt_text::show::Term,
        marked: &[antt_text::copy::Instance],
        t: TmId,
        room: &Unfolded,
    ) -> Option<(TmId, Vec<antt_text::copy::Instance>)> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        // (in a goal's room alone: a message is cut in the middle of a long term, and the `let`s would be all that is left to read)
        if marked.is_empty() || room.untried || room.whole.get() != crate::report::GOAL_PRINT_CAP {
            return None;
        }
        // (a first copy that `antt check` shows whole does not give way to one that it cuts)
        let most = crate::report::WHOLE_IN_TEXT;
        if !room.again.get() && crate::message::antt_syntax::term(copy).len() <= most {
            room.most_with_lets.set(Some(most));
        }
        room.trees.set(MOST_MEASURED);
        (room.left).set(room.most_with_lets.get().unwrap_or(room.whole.get()));
        let (mut met, mut lets) = (Vec::new(), Vec::new());
        let found =
            (marked.iter()).try_for_each(|it| self.bind(it, true, &mut met, &mut lets, room));
        room.left.set(0);
        found?;
        let over = self.charged(room, |s, spare| {
            (room.moved.borrow_mut()).shift(ts, s, (t, 0), lets.len() as u32, spare)
        })?;
        let beneath = (lets.iter().rev()).fold(over, |body, ((d, _), ty, value)| {
            let whole = self.globals.def(*d).map_or("", |def| &*def.name);
            let own = segments(whole).rev().find_map(|it| match it {
                Segment::User(own) => Some(own),
                Segment::Made(_) => None,
            });
            let name = ts.name(match own {
                Some(own) if antt_text::atoms::has_a_hole(own) => "f",
                Some(own) if !antt_text::names::numbered_by_antt(whole) => own,
                _ => "x",
            });
            ts.add(Tm::Let(name, *ty, *value, body))
        });
        let bound = lets.iter().map(|(it, _, value)| (it.clone(), *value));
        *room.bound.borrow_mut() = bound.collect();
        Some((beneath, lets.into_iter().map(|(it, ..)| it).collect()))
    }

    /// Adds `it` to `lets`, with its type and itself as a term, after what its type and body name. `marked`: the copy marks it, so it is bound also if it is a plain shorthand.
    fn bind(
        &self,
        it: &antt_text::copy::Instance,
        marked: bool,
        met: &mut Vec<antt_text::copy::Instance>,
        lets: &mut Vec<(antt_text::copy::Instance, TmId, TmId)>,
        room: &Unfolded,
    ) -> Option<()> {
        if self.stack().exhausted() {
            self.limit_felt(super::error::Limit::Stack);
            return None;
        }
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        if met.contains(it) {
            return Some(());
        }
        met.push(it.clone());
        if room.left.get() == 0 {
            return None;
        }
        let (d, levels) = it;
        let ids: Vec<_> = levels.iter().map(|l| ts.level(l.clone())).collect();
        let value = ts.add(Tm::Def(*d, ts.level_args(&ids)));
        let declared = self.def_read(*d)?.ty;
        let declared = match ts.get(declared) {
            Tm::SubTy(a, ..) => room.copy(ts, declared, a),
            _ => room.copy(ts, declared, declared),
        };
        let ty = self.charged(room, |s, _| {
            super::termmap::at_levels(ts, s, declared, levels)
        })?;
        let (body, plain) = self.unfolded(value, room)?;
        let mut named = Vec::new();
        ts.for_each_reachable(&[ty, body], |_, node| {
            room.measured(1);
            // (a node that is written writes a byte or more)
            room.left.set(room.left.get().saturating_sub(1));
            if let Tm::Def(e, at) = node {
                named.push((e, at));
            }
        });
        for (e, at) in named {
            if self.numbered_by_antt(e) || self.cannot_be_written(e) {
                let at = (0..at.len()).map(|i| ts.level_arg(at, i)).collect();
                self.bind(&(e, at), false, met, lets, room)?;
            }
        }
        if marked || !plain {
            self.printed(ty);
            lets.push((it.clone(), ty, value));
        }
        Some(())
    }

    /// Whether a `let` of the last walk binds `d` at `levels`.
    fn is_bound(&self, d: DefId, levels: antt_terms::syntax::LevelArgs, room: &Unfolded) -> bool {
        let ts = self.terms();
        let at = || (0..levels.len()).map(|i| ts.level_arg(levels, i));
        (room.bound.borrow().iter()).any(|((e, its), _)| *e == d && its.iter().cloned().eq(at()))
    }

    /// The work of [`Self::stands_for`], which gives the room back if this answers `None`. With the term: whether it has been looked through and counted
    /// ([`Self::can_be_written`]). A definition that antt numbered and a plain shorthand are given out as they are, room or none, in both walks, as long as any of [`MOST_MEASURED`] is left, and are not tried. (A plain
    /// shorthand may be one that is out of reach, so it can be unfolded beside a mark that stays.)
    /// Any other is given out as what it comes to at its head ([`Self::comes_to`]); in the second walk, as the datum that it computes to ([`Self::computes_to`]).
    fn stands_for_within(&self, t: TmId, room: &Unfolded) -> Option<(TmId, bool)> {
        // (this and [`Self::can_be_written`] call each other, once for each name that stands within another's body)
        if self.stack().exhausted() {
            self.limit_felt(super::error::Limit::Stack);
            return None;
        }
        // (a component of what such a definition gives, `(pf n).0 m`, and what it gives at a dimension, `lp i`, are for [`Self::comes_to`] as they stand)
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        let (meant, as_it_is) = match ts.get(head_of(ts, t)) {
            Tm::Proj(whole, _) if self.is_headed_by_a_name_no_text_writes(whole) => (t, false),
            Tm::ExtApp(run) if self.is_headed_by_a_name_no_text_writes(ts.arg(run, 0)) => {
                (t, false)
            }
            _ => match self.unfolded(t, room) {
                Some(unfolded) => unfolded,
                None if room.again.get() && self.is_headed_by_a_name_no_text_writes(t) => {
                    (self.computes_to(t, room)?, true)
                }
                None => return None,
            },
        };
        if as_it_is {
            self.printed(meant);
            return Some((meant, false));
        }
        let meant = self.comes_to(meant, room)?;
        // (a mark is short and says what it is: it gives way only to what passes this look-through)
        if !self.can_be_written(meant, room) {
            return None;
        }
        self.printed(meant);
        Some((meant, true))
    }

    /// `t`, an application of a definition whose name cannot be written, or such a definition alone, with that definition unfolded once: [`Self::stands_for`]
    /// says how. With the term: whether antt numbered the definition, or it is a plain shorthand. What holds a sealed definition's body is not unfolded where it
    /// can be written by that definition's name ([`Self::by_the_sealed_name`]): that counts as a plain shorthand.
    fn unfolded(&self, t: TmId, room: &Unfolded) -> Option<(TmId, bool)> {
        // (it calls itself, once for each field that stands before an applied field, and once for a sealed definition)
        if self.stack().exhausted() {
            self.limit_felt(super::error::Limit::Stack);
            return None;
        }
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        let (head, args) = spine_of(ts, t);
        // (A field of what stands for a record value, applied: `(ops T).op U`. The printer takes a field's component by itself only where the field is
        // not applied, `antt_text::copy`'s `component_meant`.)
        if let (Tm::Proj(of, field), false) = (ts.get(head), args.is_empty()) {
            let (value, plain) = self.unfolded(of, room)?;
            let Tm::Rec(fields) = ts.get(value) else {
                return None;
            };
            let component = (0..fields.len())
                .map(|k| ts.field(fields, k))
                .find_map(|(label, component)| (label == field).then_some(component))?;
            let meant = self.charged(room, |s, _| applied_on_terms(ts, s, component, &args))?;
            return synthesizes_by_its_head(ts, meant).then_some((meant, plain));
        }
        let Tm::Def(d, levels) = ts.get(head) else {
            return None;
        };
        // (no module is set while antt's built-in texts are checked)
        if self.table.home.prefix.is_empty() {
            return None;
        }
        // (the `coe` that a tactic wrote under a name, which takes no room)
        if let (true, [r, s, family, x, more @ ..]) =
            (self.prim().is_some_and(|p| p.coerced == d), &args[..])
            && let Tm::ILam(i, line) = ts.get(*family)
        {
            let coe = ts.add(Tm::Coe(*r, *s, ts.add(Tm::Bind(i, line)), *x));
            return Some((more.iter().fold(coe, |f, a| ts.add(Tm::App(f, *a))), true));
        }
        // (a definition that antt made and numbered, wherever it stands: no reader can write its name)
        if self.numbered_by_antt(d) {
            let meant = (self.as_a_field(d, levels, &args, room))
                .or_else(|| self.the_call_around(t, room))
                .or_else(|| self.body_applied(d, levels, &args, room));
            return Some((meant?, true));
        }
        if let Some(call) = self.by_the_sealed_name(d, levels, &args, &room.assumed) {
            return Some((call, true));
        }
        if room.named.borrow().contains(&d) || !self.cannot_be_written(d) {
            room.named.borrow_mut().insert(d);
            return None;
        }
        // (a sealed definition, where it unfolds, is what holds its body)
        if let Some(held) = self.what_holds_its_body(d, levels, room) {
            let call = args.iter().fold(held, |f, a| ts.add(Tm::App(f, *a)));
            return self.unfolded(call, room);
        }
        let body = self.def_body_read(d)?.term()?;
        // (a function by clauses that is given fewer arguments than its clauses take, `map localTy xs`, is unfolded under the λs that η gives)
        match self.arguments_that_its_clauses_lack(body, args.len()) {
            Some(lacks) => {
                let args = self.with_the_variables_of_eta(&args, lacks, room)?;
                let (unfolded, _) = self.at_its_arguments(body, levels, &args, room)?;
                let x = ts.name("x");
                let under = (0..lacks).fold(unfolded, |body, _| ts.add(Tm::Lam(x, body)));
                Some((under, false))
            }
            None => self.at_its_arguments(body, levels, &args, room),
        }
    }

    /// If `t` applies the definition that antt admitted for a function's eliminator alone (matches §9.8a): the call of that function which unfolds to `t`, if a text can write it.
    fn the_call_around(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
        use antt_terms::syntax::Tm;
        let (ts, how) = (self.terms(), (false, None));
        let call = self.call_read(t, &room.assumed, &room.read, &[], None, how)?;
        let levels: Vec<_> = call.levels.into_iter().map(|l| ts.level(l)).collect();
        let head = ts.add(Tm::Def(call.shown, ts.level_args(&levels)));
        let applied = |f, arg: Option<super::shown_calls::Solution>| {
            Some(ts.add(Tm::App(f, arg.filter(|arg| arg.beneath == 0)?.body)))
        };
        (call.args.into_iter().try_fold(head, applied))
            .filter(|_| !self.cannot_be_written(call.shown))
    }

    /// Whether the node `part` may stand in a plain shorthand: no elimination, no binder but a λ's or a Π's, no name that
    /// antt made.
    fn may_stand_in_a_plain_shorthand(&self, part: TmId) -> bool {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        match ts.get(part) {
            // (a typed binder's annotation, which is shown on its binder)
            Tm::Let(..) if super::termmap::keeps_an_annotation(ts, part) => true,
            Tm::Elim(..) | Tm::Let(..) | Tm::ExtLam(..) | Tm::Ext(..) | Tm::Bind(..) => false,
            // (One with no row is one that antt made: another module's `where`-bound function, an auxiliary definition. A twin counts as the `abbrev`
            // whose body it holds: [`super::twin`].)
            Tm::Def(named, _) => (self.table)
                .row_of_definition(self.whose_twin(named).unwrap_or(named))
                .is_some_and(|g| self.row(g).kind != crate::scope::GlobalKind::Lifted),
            _ => true,
        }
    }

    /// `body`, the body of a definition whose name cannot be written, at `levels` and `args`: the rest of [`Self::unfolded`], which says what is answered.
    fn at_its_arguments(
        &self,
        whole: TmId,
        levels: antt_terms::syntax::LevelArgs,
        args: &[TmId],
        room: &Unfolded,
    ) -> Option<(TmId, bool)> {
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        let (mut body, mut taken) = self.beneath_its_binders(whole, args.len())?;
        // A function by clauses is `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā`: the variable of the `let` stands once, at the head. (Or `(f.@elim ā).k b̄`, or with
        // `Y.rec_below P (elim …)` for the value: [`applies_its_let`], [`binds_what_clauses_compile_to`].) Such a `let` is put in; any other is printed as it stands.
        let mut compiled = None;
        if let Tm::Let(name, _, elim, under) = ts.get(body)
            && binds_what_clauses_compile_to(ts, name, elim)
            && let Some(lams) = applies_its_let(ts, under)
        {
            // (a guard: η has given a call all the arguments that it can be given, so this is one that lacks a dimension, a cofibration or a proof)
            if args.len() - taken < lams {
                return None;
            }
            let (before, mut rest) = (taken, under);
            for _ in 0..lams {
                let (Tm::Lam(_, b) | Tm::ILam(_, b)) = ts.get(rest) else {
                    return None;
                };
                (rest, taken) = (b, taken + 1);
            }
            (compiled, body) = (Some((elim, before)), rest);
        }
        // A PLAIN SHORTHAND: no elimination, binders by λ and Π alone, no name that antt made, at most [`SHORTHAND_NODES`] nodes.
        // (The scan also bounds the work: what any other body comes to is counted as a tree, below.)
        let parts = [Some(body), compiled.map(|(elim, _)| elim)];
        let (mut todo, mut met) = (
            parts.into_iter().flatten().collect::<Vec<_>>(),
            crate::hash::Set::<TmId>::default(),
        );
        let mut plain = true;
        while let Some(part) = todo.pop() {
            if !met.insert(part) {
                continue;
            }
            if met.len() > crate::report::GOAL_PRINT_CAP.min(room.to_measure()?) {
                room.measured(met.len());
                return None;
            }
            plain &= self.may_stand_in_a_plain_shorthand(part);
            // (With no room left, as in the second walk, what is not plain would be turned down: no work is done for it.)
            if !plain && room.left.get() == 0 {
                room.measured(met.len());
                room.fell_short.set(true);
                return None;
            }
            ts.each_child(part, &mut |child| todo.push(child));
        }
        // (as a tree: equal nodes of an admitted body are one, and each is written out)
        let mut as_a_tree: Vec<TmId> = parts.into_iter().flatten().collect();
        for _ in 0..SHORTHAND_NODES {
            let Some(part) = as_a_tree.pop() else { break };
            ts.each_child(part, &mut |child| as_a_tree.push(child));
        }
        plain &= as_a_tree.is_empty();
        room.measured(met.len());
        if !plain && room.left.get() == 0 {
            room.fell_short.set(true);
            return None;
        }
        self.small_as_trees(args, room)?;
        let body = room.copy(ts, whole, body);
        let compiled = compiled.map(|(elim, before)| (room.copy(ts, whole, elim), before));
        // (after the count: it walks what stands beneath the λs once for each of them)
        let body = match compiled {
            Some(_) => body,
            None => self.eta_contracted(body)?,
        };
        let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        let meant = self.charged(room, |s, spare| {
            let body = super::termmap::at_levels(ts, s, body, &at);
            let body = with_its_eliminators_put_in(ts, s, body);
            let given = match compiled {
                None => args[..taken].to_vec(),
                Some((elim, before)) => {
                    let elim = super::termmap::at_levels(ts, s, elim, &at);
                    let elim = with_its_eliminators_put_in(ts, s, elim);
                    let elim =
                        super::termmap::instantiate_sparing(ts, s, elim, &args[..before], spare);
                    [&args[..before], &[elim], &args[before..taken]].concat()
                }
            };
            super::termmap::instantiate_sparing(ts, s, body, &given, spare)
        })?;
        // (The arguments that are left over go beneath a `let` ([`Self::at_by_beta`]), or into a λ that they meet.)
        let meant = match ts.get(meant) {
            Tm::Let(..) if taken < args.len() => self.at_by_beta(meant, &args[taken..], room)?,
            _ => self.charged(room, |s, _| applied_on_terms(ts, s, meant, &args[taken..]))?,
        };
        // (What the arguments make when they are put in is contracted: `fst p = p.0` at `(b, b)` is `b`. What is left at the head after that, a path's λ
        // or a record value that is applied or projected, is something for which antt synthesizes no type.)
        if !synthesizes_by_its_head(ts, meant) {
            return None;
        }
        Some((meant, plain))
    }

    /// `terms`, each as it reads beneath one binder more than it stands beneath. `None`: one is too large ([`Self::small_as_trees`]), or too little stack was left.
    fn beneath_one_binder_more(&self, terms: &[TmId], room: &Unfolded) -> Option<Vec<TmId>> {
        let ts = self.terms();
        self.small_as_trees(terms, room)?;
        self.charged(room, |s, spare| {
            let moved = terms
                .iter()
                .map(|a| super::termmap::shift_sparing(ts, s, *a, 1, spare));
            moved.collect()
        })
    }

    /// What `t` comes to at its head, on terms: a definition there whose name cannot be written is unfolded ([`Self::unfolded`]); what an eliminator there
    /// eliminates is brought to ITS head's form first; and where that is a constructor, the case is taken ([`Self::case_taken`]). So `pre (dd zero)` comes to
    /// `pre zero` and then to a case of `pre`, where `elim (elim 0 as …) as …` would not be read. An eliminator's cases that are definitions which antt numbered are written
    /// out before all that ([`Self::cases_of`]), also where it is stuck. What a projection there is taken from is brought to its head's form too, and where that is a tuple, the
    /// component is taken; where it is a `let`, the projection and the arguments go beneath it. So too what is applied at dimensions: a λ over all of them
    /// is met by them. A `let` at the head stays, and what stands beneath it is brought to its head's form, with the arguments; an eliminator goes beneath a
    /// `let` around what it eliminates. Only the `let` of an `elim e [ … ]` with no motive gives way, where `e` comes to a constructor whose case can be taken
    /// ([`Self::case_of_what_a_let_binds`]). `t` itself if nothing of that stands at its head.
    /// `None`: a name there does not unfold, or there were too many steps or too little stack.
    fn comes_to(&self, mut t: TmId, room: &Unfolded) -> Option<TmId> {
        use antt_terms::syntax::Tm;
        if self.stack().exhausted() {
            self.limit_felt(super::error::Limit::Stack);
            return None;
        }
        let ts = self.terms();
        loop {
            room.step()?;
            let (head, mut args) = spine_of(ts, t);
            t = match ts.get(head) {
                Tm::Def(d, _) if self.numbered_by_antt(d) || self.cannot_be_written(d) => {
                    self.unfolded(t, room)?.0
                }
                // (A function of a `mutual` block that shares the type it matches on with another is a component of what their one eliminator gives, `(elim … n).1 ā`.)
                Tm::Proj(whole, label) if self.may_compute(whole) => {
                    let came_to = self.comes_to(whole, room)?;
                    // (The projection and the arguments go beneath a `let`, as arguments do in [`Self::at_by_beta`]: antt synthesizes no type for
                    // `(let y : ℕ = 0 in (y, y)).0`.)
                    if let Tm::Let(x, ty, value, under) = ts.get(came_to) {
                        let moved = self.beneath_one_binder_more(&args, room)?;
                        let head = ts.add(Tm::Proj(under, label));
                        let beneath = moved.iter().fold(head, |f, a| ts.add(Tm::App(f, *a)));
                        let beneath = self.comes_to(beneath, room)?;
                        return Some(ts.add(Tm::Let(x, ty, value, beneath)));
                    }
                    let component = match ts.get(came_to) {
                        Tm::Rec(fields) => (0..fields.len())
                            .map(|k| ts.field(fields, k))
                            .find_map(|(l, component)| (l == label).then_some(component)),
                        _ => None,
                    };
                    match component {
                        Some(component) => self.at_by_beta(component, &args, room)?,
                        None if came_to == whole => return Some(t),
                        None => {
                            let head = ts.add(Tm::Proj(came_to, label));
                            return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a))));
                        }
                    }
                }
                // (An application at dimensions: what is applied is brought to its head's form, and a λ over all the dimensions is met by them. antt synthesizes no type
                // for `(λ i. loop i) j`.)
                Tm::ExtApp(run) if self.may_compute(ts.arg(run, 0)) => {
                    let of = ts.arg(run, 0);
                    let came_to = self.comes_to(of, room)?;
                    let mut at: Vec<TmId> = (1..run.len()).map(|k| ts.arg(run, k)).collect();
                    // (how many dimensions it binds, beneath the `let`s that [`Self::at_by_beta`] goes beneath)
                    let (mut binds, mut under) = (0, came_to);
                    loop {
                        (binds, under) = match ts.get(under) {
                            Tm::ExtLam(_, b) => (binds + 1, b),
                            Tm::Let(_, _, _, b) => (binds, b),
                            _ => break,
                        };
                    }
                    if binds >= at.len() {
                        at.extend(&args);
                        self.at_by_beta(came_to, &at, room)?
                    } else if came_to == of {
                        return Some(t);
                    } else {
                        at.insert(0, came_to);
                        let head = ts.add(Tm::ExtApp(ts.args(&at)));
                        return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a))));
                    }
                }
                // (the `let` of an `elim e [ … ]` with no motive, where `e` comes to a constructor whose case can be taken: that case)
                Tm::Let(x, _, value, under)
                    if let Some(case) =
                        self.case_of_what_a_let_binds(x, value, under, &args, room) =>
                {
                    case
                }
                // (What stands beneath a `let` is brought to its head's form there, with the arguments, which go beneath it as in [`Self::at_by_beta`].)
                Tm::Let(x, ty, value, under) => {
                    let moved = self.beneath_one_binder_more(&args, room)?;
                    let beneath = moved.iter().fold(under, |f, a| ts.add(Tm::App(f, *a)));
                    let came_to = self.comes_to(beneath, room)?;
                    return Some(match came_to == under {
                        true => t,
                        false => ts.add(Tm::Let(x, ty, value, came_to)),
                    });
                }
                // (the functions of a `mutual` block share their cases, each a definition that antt made and numbered: those are written out first)
                Tm::Elim(..) if let Some(written_out) = self.cases_of(t, room) => written_out,
                Tm::Elim(sort, _) => {
                    let d = self.data_read(sort.data)?;
                    let at = d.elim_shared() + d.sorts[sort.sort as usize].nindices as usize;
                    let Some(&eliminated) = args.get(at) else {
                        return Some(t);
                    };
                    args[at] = self.comes_to(eliminated, room)?;
                    // (The eliminator goes beneath a `let` around what it eliminates, as a projection does above: the compiler of matches puts one around a case of a
                    // function into an indexed family, `let n' : ℕ = suc n in vcons …`, and the constructor beneath it is what the case is taken at.)
                    if let Tm::Let(x, ty, value, under) = ts.get(args[at]) {
                        let (before, after) = args.split_at(at);
                        let others: Vec<TmId> = before.iter().chain(&after[1..]).copied().collect();
                        let moved = self.beneath_one_binder_more(&others, room)?;
                        let its = moved[..at].iter().chain([&under]).chain(&moved[at..]);
                        let beneath = its.fold(head, |f, a| ts.add(Tm::App(f, *a)));
                        let beneath = self.comes_to(beneath, room)?;
                        return Some(ts.add(Tm::Let(x, ty, value, beneath)));
                    }
                    match self.case_taken(sort, head, &args, room) {
                        Some(case) => case,
                        None if args[at] == eliminated => return Some(t),
                        None => return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a)))),
                    }
                }
                _ => return Some(t),
            };
        }
    }

    /// The datum that the closed call `t` computes to: constructors that can be written here, and literals, in no more nodes than the call has, since nothing tries
    /// the second walk's length. `None` also if `t` is large, has a free variable, or is refused by the kernel's rules as `antt-values` has them, which refuse a metavariable, a level parameter, and a
    /// term with no type, as a refused declaration's print may hold. The task assumes nothing, so the call and the datum are equal wherever they are shown. The task's
    /// steps count against [`MOST_MEASURED`].
    fn computes_to(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
        use crate::values::read::{Q, Unfolding};
        use antt_terms::syntax::Tm;
        let ts = self.terms();
        room.to_measure()?;
        let nodes = super::termmap::size_at_most(ts, t, SHORTHAND_NODES)?;
        room.measured(nodes);
        if room.dear.get() == DEAR_CALLS || !antt_text::print::free_indices(ts, t).0.is_empty() {
            return None;
        }
        let session = self.globals.limits();
        let limits = antt_terms::store::Limits {
            stack: self.stack(),
            ..session.with_max_steps(session.max_steps.min(STEPS_OF_A_CLOSED_CALL))
        };
        let mut blank = false;
        ts.for_each_reachable(&[t], |_, form| blank |= matches!(form, Tm::Meta(_)));
        let made = crate::values::computing(*self, limits, |r| {
            let at = r.holding(&[]);
            (!blank && r.checks(at, t, None)).then_some(())?;
            let value = r.eval(at, t);
            Some(r.quote_in(Q::new(0), value, Unfolding::Everything))
        });
        room.measured(made.steps as usize);
        let datum = match made.or_noted(self.rec)? {
            Ok(datum) => datum?,
            // (the bound above is the same in every run, so the print may be saved; a lower `--step-limit` or any other limit is this run's, so it may not)
            Err(met) => {
                let met = super::error::Limit::of(met.resource);
                let of_steps = met.rank() == super::error::Limit::Steps.rank();
                if !of_steps || limits.max_steps != STEPS_OF_A_CLOSED_CALL {
                    self.limit_felt(met);
                }
                room.dear.set(room.dear.get() + 1);
                return None;
            }
        };
        super::termmap::size_at_most(ts, datum, nodes)?;
        let mut todo = vec![datum];
        while let Some(part) = todo.pop() {
            match ts.get(part) {
                Tm::Con(c, _) if !self.has_no_text(antt_text::copy::Referent::Con(c)) => {}
                Tm::Lit(l) if ts.with_lit(l, |lit| lit.bytes.len() <= BYTES_OF_A_LITERAL) => {}
                _ => return None,
            }
            ts.each_child(part, &mut |child| todo.push(child));
        }
        Some(datum)
    }

    /// What the copier is given so that `room` starts afresh at each walk, and the copy is tried (`antt_text::copy::Copier::keeping_a_count`; [`Unfolded`]).
    fn count(self, room: &std::rc::Rc<Unfolded>) -> antt_text::copy::Count<'a> {
        let (begun, asked, binds) = (room.clone(), room.clone(), room.clone());
        let with_lets = room.clone();
        antt_text::copy::Count {
            begins: Box::new(move |walk| {
                begun.fell_short.set(false);
                begun.tried.set(false);
                begun.again.set(walk.again);
                begun.dear.set(0);
                begun.levels_named.set(walk.levels_named);
                begun.steps.set(0);
                let share = if self.table.in_a_trial.get() { 16 } else { 1 };
                begun.trees.set(MOST_MEASURED / share);
                begun.known.borrow_mut().clear();
                begun.paid.borrow_mut().clear();
                begun.stay.borrow_mut().clear();
                begun.whole.set(begun.one_line_of(walk.cap));
                begun
                    .left
                    .set(if walk.again { 0 } else { begun.whole.get() });
                if !walk.again && !walk.with_lets {
                    begun.bound.borrow_mut().clear();
                    begun.moved.take();
                    begun.most_with_lets.take();
                }
            }),
            binding: Box::new(move |copy, marked, t| self.beneath_lets(copy, marked, t, &binds)),
            stands: Box::new(move |copy| {
                let text = crate::message::antt_syntax::term(copy);
                let (marks, most) = (
                    crate::report::marks_in(&text),
                    (with_lets.most_with_lets.get()).unwrap_or(with_lets.one_line_of(copy.cap())),
                );
                !marks.item && !marks.hidden && shows_no_hindrance(&text, most)
            }),
            again: Box::new(move |copy| {
                if asked.untried {
                    return false;
                }
                let tried = asked.tried.get() || !asked.stay.borrow().is_empty();
                asked.fell_short.get()
                    || (tried
                        && !shows_no_hindrance(
                            &crate::message::antt_syntax::term(copy),
                            asked.one_line_of(copy.cap()),
                        ))
            }),
        }
    }

    /// Whether no text of this module can write the name of the definition `d`: it is private to another module, a `where` block binds it, antt
    /// generated the name (`hint.@generated`: the value of an `open` line that is a call), or it is out of reach
    /// ([`Self::would_be_marked_out_of_reach`]). The look at its row is noted.
    fn cannot_be_written(&self, d: DefId) -> bool {
        use crate::scope::GlobalKind;
        let Some(whole) = self.globals.def(d).map(|def| &def.name) else {
            return false;
        };
        if Made::Generated.above(whole).is_some() || self.has_no_names() {
            return true;
        }
        match self.table.row_of_definition(d).map(|g| self.row(g)) {
            Some(row) if row.kind == GlobalKind::Def => self.is_kept_from_here(d, whole, &row),
            // (A `where`-bound function; one of another module has no row. So too `f.@unfolding`, which holds a sealed definition's body.)
            row => row.is_none_or(|row| row.kind == GlobalKind::Lifted) && lifted_out(whole),
        }
    }

    /// Whether the definition `d`, of the whole name `whole` and the row `row`, is private to another module or out of reach ([`Self::would_be_marked_out_of_reach`]).
    fn is_kept_from_here(&self, d: DefId, whole: &str, row: &Row<'_>) -> bool {
        (row.private && self.table.keeps_from_here(whole, row.name, row.kind))
            || self.would_be_marked_out_of_reach(d, whole)
    }

    /// Whether the definition `d` was declared by a text and is private to another module or out of reach: no text can write its name, wherever in this module the text
    /// stands. Narrower than [`Self::cannot_be_written`], which also holds of names that antt made. Some of those a text can write in another way, at some places: a
    /// `where`-bound function by its own name inside its declaration; a field of an `open` line's value by the name that the line gives it, within the line's reach; a twin by
    /// its `abbrev`'s name. The copier knows the place. The look at the row is noted.
    pub(crate) fn is_written_nowhere_here(&self, d: DefId) -> bool {
        // (no module is set while antt's built-in texts are checked)
        if self.table.home.prefix.is_empty() {
            return false;
        }
        let Some(whole) = self.globals.def(d).map(|def| &def.name) else {
            return false;
        };
        let made_by_antt = Made::Generated.above(whole).is_some() || lifted_out(whole);
        !made_by_antt
            && (self.table.row_of_definition(d).map(|g| self.row(g))).is_some_and(|row| {
