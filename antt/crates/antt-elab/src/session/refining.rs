// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The core in the session: what it is asked, its door to the kernel, and what the session makes of its answer.

use super::*;
use crate::elab::termmap::outside_a_task;
use crate::trees::{lower, rows};
use crate::values::{declared::Declared as Stated, denied::Asked};
use antt_terms::globals::DefBody;
use antt_terms::syntax::{DataId, DefId, TmId};
use antt_text::door::parts;
use antt_text::names;
use antt_tree::finding::{self, KernelKind};
use antt_tree::looks::Mark;
use antt_tree::made::{About, Answer, Ask, Hole, HoleIs, Made, Mode, Part, Role, Signature, What};
use antt_values::limit::caught;

/// What the group in hand has put.
#[derive(Default)]
pub(super) struct Door {
    /// what the run evaluates with
    copy: Option<std::sync::Arc<crate::values::Loaded>>,
    /// the run is made for its recursive calls alone, and a tactic's no is passed over
    pub(super) holds_calls: bool,
    /// the run's kernel group is open
    is_open: bool,
    /// a definition may have no body: as an axiom; for its holes
    may_assume: [bool; 2],
    /// the last definition that was put is `f.@unfolding`, so the sealed `f` comes next
    held: bool,
    pub(super) took: Took,
    micros: u64,
    /// for each member of a block after the first: its kernel name, and its share of `took` and `micros`
    of_members: Vec<(String, Took, u64)>,
    of_the_first: Took,
    auxiliary: Vec<AuxReport>,
    /// `auxiliary` as it was when the kernel last refused a definition
    listed_at_a_refusal: Vec<AuxReport>,
    /// the kernel's refusals, by their numbers
    said: Vec<Refusal>,
    /// what the kernel had read when a limit last stopped it
    read_at_a_limit: antt_terms::trace::Trace,
    /// for each open mark: how many auxiliary definitions there were, and how many items had been put
    marks: Vec<(usize, usize)>,
    data: Option<(DataId, antt_terms::data::DataSig)>,
    /// [`crate::elab::Lent`]
    lent: (
        Vec<Vec<Option<ImplicitBinder>>>,
        Vec<crate::elab::decl::FormerSkeleton>,
    ),
    /// of a promise: the symbol, the holder and the constant, each with its name and what its check took
    promised: Vec<(DefId, String, TaskCost)>,
    /// the kernel's steps for projection functions and derived definitions
    generated: u64,
    /// the definitions that were given an id
    given: Vec<(DefId, String)>,
    /// what holds the body of a sealed definition
    holder: Option<DefId>,
    /// how many marks were open when a promise was kept
    kept: usize,
    /// [crate::elab::Spent::tactic_calls]
    dear_calls: Vec<crate::elab::DearCall>,
}

impl Door {
    fn keep_the_reads(&mut self, said: &Result<bool, antt_terms::Error>) {
        if let Err(no) = said
            && (no.limit).is_some_and(|it| it != antt_terms::store::Resource::Body)
        {
            self.read_at_a_limit.clone_from(no.reads());
        }
    }
}

/// Of the constructors of a group's data types, and of these.
fn implicit_places(
    tree: &antt_tree::Tree,
) -> (
    Vec<Vec<Option<ImplicitBinder>>>,
    Vec<crate::elab::decl::FormerSkeleton>,
) {
    use antt_tree::syntax::{Binder, BinderKind, DeclId, DeclKind, List, Tm};
    let add = |all: &mut Vec<_>, binders: List<Binder>| {
        for b in &tree[binders] {
            let instance = b.kind == BinderKind::Instance;
            let place = |name: &str| {
                let name = name.to_string();
                (instance || b.kind == BinderKind::Implicit)
                    .then_some(ImplicitBinder { name, instance })
            };
            all.extend(tree[b.vars].iter().map(|&x| place(tree.name(tree[x].name))));
            all.extend(b.vars.is_empty().then(|| place("_")));
        }
    };
    let along = |mut all: Vec<_>, mut ty| {
        while let Tm::Pi(binders, cod) = tree[ty] {
            add(&mut all, binders);
            ty = cod;
        }
        all
    };
    let (mut fields, mut formers) = (Vec::new(), Vec::new());
    for d in (0..tree.decls()).map(DeclId::new) {
        if let DeclKind::Data { params, ty, cons } = tree[d].kind {
            let mut all = Vec::new();
            (tree[tree.blocks].iter().map(|it| it.params).chain([params]))
                .for_each(|it| add(&mut all, it));
            formers.push((along(all, ty), Vec::new()));
            fields.extend(tree[cons].iter().map(|c| along(Vec::new(), c.ty)));
        }
    }
    (fields, formers)
}

/// Room for the trees of groups.
#[derive(Default)]
pub(crate) struct Cores {
    trees: std::sync::Mutex<Vec<antt_tree::Tree>>,
}

fn kernel_kind(kind: antt_terms::ErrorKind) -> KernelKind {
    macro_rules! alike {
        ($($k:ident)*) => { match kind { $(antt_terms::ErrorKind::$k => KernelKind::$k,)* } };
    }
    alike!(MetaInKernel UnboundVariable UnknownDefinition LevelArity LevelScope LevelTooLarge DuplicateDefinition ExpectedType
        ExpectedFunction ExpectedRecord InvalidRecordType FieldMismatch UnknownField CannotInfer TypeMismatch NotYetSupported
        InvalidSignature UnknownData ExpectedDataType ConstructorArity IndexMismatch InvalidLiteral Internal ResourceLimit
        ExpectedDimension ExpectedCofibration NotKan BoundaryMismatch ExpectedPath ExtBoundaryScope AnnotationMismatch
        CofibrationNotEntailed IllSorted InvalidSeal ExpectedVType ExpectedComposite)
}

pub(super) fn limit(it: Limit) -> finding::Limit {
    macro_rules! alike {
        ($($k:ident)*) => { match it { $(Limit::$k => finding::Limit::$k,)* } };
    }
    alike!(Steps Toil Bytes Rows Stack Ids Arena Memory Body)
}

/// The limit at which a run stopped, if it did. `Err`: it broke, and may not have handed in its reads.
pub(super) fn stopped_at(stop: &antt_tree::Finding) -> Result<Option<Limit>, ()> {
    use finding::{Internal, KernelRejected as K, Matter};
    match &stop.matter {
        Matter::KernelRejected(K::ElaborationMetALimit { met, .. }) => {
            Ok(Some(host::old_limit(*met)))
        }
        Matter::KernelRejected(K::RefusedByTheKernel { refused }) => {
            Ok(refused.limit.map(host::old_limit))
        }
        Matter::Internal(Internal::ElaborationStoppedOnAnInternalCheck { .. }) => Err(()),
        Matter::KernelRejected(K::DerivedDefinitionMetALimit { limit, .. }) => {
            Ok(limit.map(host::old_limit))
        }
        Matter::KernelRejected(K::PreparingTheDerivedDefinitionsMetALimit { limit, .. }) => {
            Ok(Some(host::old_limit(*limit)))
        }
        _ => Ok(None),
    }
}

fn members_of(group: &Scoped) -> &[Scoped] {
    match &group.kind {
        ScopedKind::Mutual(members) => members,
        _ => std::slice::from_ref(group),
    }
}

fn fields_opened(all: Option<Vec<antt_tree::made::Opened>>) -> Option<crate::scope::FieldsOpened> {
    let field = |it: antt_tree::made::Opened| crate::scope::FieldOpened {
        row: it.row.map(|g| GlobalId(g.0)),
        labels: it.labels,
        fixity: it.fixity.map(rows::old_fixity),
    };
    Some(all?.into_iter().map(field).collect())
}

/// Without the `None`s at its end, to save memory: a loaded library holds a row for each constructor.
fn to_the_last<T>(mut all: Vec<Option<T>>) -> Vec<Option<T>> {
    all.truncate(
        all.iter()
            .rposition(Option::is_some)
            .map_or(0, |last| last + 1),
    );
    all
}

/// A group with no text.
fn nothing() -> Scoped {
    Scoped {
        ast: Default::default(),
        kind: ScopedKind::Mutual(Vec::new()),
        private: false,
        sealing: Default::default(),
        levels: Vec::new(),
        modules: Vec::new(),
        fixities: Vec::new(),
        opened: Vec::new(),
    }
}

fn probes_round_a_member(tree: &antt_tree::Tree) -> Vec<Span> {
    use antt_tree::syntax::{Tm, TmId};
    let names_one = |e: &TmId| {
        let mut found = false;
        if let Tm::Hole {
            contents: Some(it), ..
        } = tree[*e]
        {
            tree.walk(it, |t| {
                found |= matches!(tree[t], Tm::Sibling(_) | Tm::Where(_));
                !found
            });
        }
        found
    };
    let all = (0..tree.tms()).map(TmId::new).filter(names_one);
    all.map(|e| crate::elab::shows::told::span(tree.at(e)))
        .collect()
}

/// A run that the core has decided.
struct Ran {
    rows: Vec<(KernelRef, crate::elab::decl::FormerSkeleton)>,
    derived: Vec<crate::elab::derived::SortDerived>,
    opened: Option<crate::scope::FieldsOpened>,
    /// where a bare hole was refused, since no type is known there
    no_type_at: Option<Span>,
    /// the probes whose contents name a member of the group
    hold_calls: Vec<Span>,
    door: Door,
    figs: Figures,
    told: telling::Told,
}

fn first_place(tk: Toks<'_>, group: &Scoped) -> Span {
    let opened = names_opened(group).iter().map(|it| it.name);
    let first = group.declared_names().into_iter().chain(opened).next();
    first.map_or(Span::default(), |it| tk.span(it))
}

fn kind_of(group: &Scoped) -> crate::report::DeclKind {
    match members_of(group)[0].kind {
        ScopedKind::Data(_) => crate::report::DeclKind::Data,
        ScopedKind::Record(_) => crate::report::DeclKind::Record,
        _ => crate::report::DeclKind::Definition,
    }
}

/// It stands by its signature, which the kernel has taken.
pub(super) fn standing(kref: KernelRef) -> Assumed {
    let (took, micros) = Default::default();
    Assumed { kref, took, micros }
}

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "it reads what the group itself has put; ids and ranks are written by name and by place in what is saved; a judgment's reads go to the recorder"
)]
impl Elaborating {
    pub(super) fn new_item(&mut self, table: antt_tree::ids::Table, whole: &str) -> (u32, u128) {
        if let ahead::Turn::OnAHand(promised, _) = &self.ahead.turn {
            let all = [promised.symbol, promised.held, promised.constant];
            if let Some(k) = promised.names().into_iter().position(|it| it == whole) {
                return (all[k].0, promised.number + k as u128);
            }
        }
        let id = self.globals.reserve(table as usize);
        if table == antt_tree::ids::Table::Def {
            self.door.given.push((DefId(id), whole.into()));
        }
        (id, self.number())
    }

    /// Gives the next definition its rank.
    fn number(&mut self) -> u128 {
        match self.ahead.turn {
            ahead::Turn::Promising(_) => {
                let which = self.door.promised.len() as u128;
                self.table.number_the_promised(&mut self.globals, which)
            }
            _ => _ = self.table.number_the_next(&mut self.globals),
        }
        self.globals.unfold_rank()
    }

    pub(super) fn mark(&mut self) -> Mark {
        self.globals.begin_group();
        let marks = &mut self.door.marks;
        marks.push((self.door.auxiliary.len(), self.globals.tail().len()));
        Mark(marks.len() as u32 - 1)
    }

    /// The mark stays open.
    pub(super) fn back_to(&mut self, Mark(mark): Mark) {
        self.close_the_marks(mark as usize);
        self.mark();
    }

    /// What the run has put from that place of the tail on is withdrawn: what the kernel read for it counts as read.
    fn what_is_withdrawn_has_read(&self, since: usize) {
        let (g, own) = (&self.globals, self.globals.tail());
        let trace = |it: &antt_terms::globals::ItemRef| match *it {
            antt_terms::globals::ItemRef::Def(d) => Some(&g.def(d)?.trace),
            antt_terms::globals::ItemRef::Data(x) => Some(&g.data(x)?.trace),
            antt_terms::globals::ItemRef::Record(r) => Some(&g.record(r)?.trace),
        };
        let all = own[since..].iter().filter_map(trace);
        let (all, hashes) = (all.flat_map(|it| &it.reads), self.table.hashes(g));
        let reads = crate::incr::of_others(hashes, all, |it| own.contains(&it));
        _ = self.recorder.kernel(hashes, &reads);
    }

    fn close_the_marks(&mut self, from: usize) {
        let since = self
            .door
            .marks
            .get(from)
            .filter(|_| from > 0)
            .map_or(0, |it| it.1);
        if since < self.globals.tail().len() && self.recorder.is_enabled() {
            self.what_is_withdrawn_has_read(since);
        }
        while self.door.marks.len() > from {
            let (auxiliary, _) = self.door.marks.pop().expect("one is open");
            self.door.auxiliary.truncate(auxiliary);
            self.globals.end_group(false);
        }
        let stands = |it: &(DefId, _, _)| self.globals.def(it.0).is_some();
        self.door.promised.retain(stands);
        if let ahead::Turn::OnAHand(promised, _) = &self.ahead.turn
            && self.door.kept > from
        {
            self.door.kept = 0;
            crate::values::take_back(&self.globals, self.door.copy.as_deref(), promised.held);
            (self.table).number_on_a_hand(&mut self.globals, promised.number, false);
        }
    }

    /// What the bodies have put since the mark is withdrawn, and the signatures that were put after it are put again.
    fn by_the_signatures_alone(
        &mut self,
        Mark(mark): Mark,
        rows: &mut [antt_tree::made::Declared],
    ) {
        use antt_tree::rows::Kernel;
        let since = &self.globals.tail()[self.door.marks[mark as usize].1..];
        let put = |row: &antt_tree::made::Declared| match row.kernel {
            Kernel::Def(d) if since.contains(&antt_terms::globals::ItemRef::Def(DefId(d))) => {
                let def = self.globals.def(DefId(d))?;
                Some((def.name.clone(), def.level_names.clone(), def.ty))
            }
            _ => None,
        };
        let put = Vec::from_iter(rows.iter().map(put));
        if put.iter().flatten().count() == since.len() {
            return;
        }
        assert!(
            self.door.may_assume[1] || put.iter().all(Option::is_none),
            "a signature stands where holes are allowed"
        );
        self.close_the_marks(mark as usize);
        for (row, put) in rows.iter_mut().zip(put) {
            let Some((name, levels, ty)) = put else {
                continue;
            };
            let levels = Vec::from_iter(levels.iter().map(|it| &**it));
            self.number();
            let cost = &mut TaskCost::default();
            let again = self
                .globals
                .add_assumed_definition_with_cost(cost, &name, &levels, ty);
            let again = self.told_here(again);
            // (the kernel has taken it before, so only a limit refuses it)
            let met = again
                .as_ref()
                .err()
                .map(|no| no.limit.map_or(Limit::Stack, Limit::of));
            met.inspect(|met| self.recorder.limit_felt(*met));
            row.kernel = again.map_or(Kernel::Unadmitted, |d| Kernel::Def(d.0));
        }
    }

    fn run_the_core(
        &mut self,
        #[cfg_attr(not(test), expect(unused_variables))] tk: Toks<'_>,
        (group, tree): (&Scoped, &antt_tree::Tree),
        mode: &Mode,
    ) -> Made {
        let at_a_limit = |met| {
            let stopped = Box::default();
            let stop = finding::KernelRejected::ElaborationMetALimit { met, stopped };
            Made {
                stop: Some(stop.at(tree[tree.root()].name.at)),
                ..Made::default()
            }
        };
        let copy = match caught(|| crate::values::loaded(&self.globals)) {
            Ok(copy) => copy,
            Err(met) => return at_a_limit(antt_refiner::limit_of(met)),
        };
        self.door.copy = Some(std::sync::Arc::clone(&copy));
        let levels =
            (0..tree.decls()).map(|d| tree[antt_tree::syntax::DeclId::new(d)].levels.len());
        self.most_levels = levels.max().unwrap_or(0);
        let crate::values::Loaded {
            session,
            idle,
            cores,
        } = &*copy;
        // (the one that this thread gave back is warm)
        let thread = std::thread::current().id();
        let mut all = cores.lock().expect("no panic");
        let own = all.iter().rposition(|it| it.0 == thread);
        let worker = own
            .map(|at| all.swap_remove(at))
            .or_else(|| all.pop())
            .map(|it| it.1);
        drop(all);
        let mut worker = worker.unwrap_or_else(|| antt_refiner::Worker::new(session));
        #[cfg_attr(not(test), expect(unused_mut))]
        let mut host = host::Host::new(self, group);
        #[cfg(test)]
        {
            let names = members_of(group)
                .iter()
                .map(|m| group_name(tk, m).to_string());
            host.declares = names.collect();
        }
        let rows = &Default::default();
        let ours = antt_tactics::Tactics {
            looks: &host,
            session,
            idle,
            rows,
        };
        let tactics = tactics::Calls::new(&host, tree, ours);
        // (a limit can be met outside the core's own catch: where a task begins, or where its reads are handed in)
        let run = || caught(|| antt_refiner::group(&mut worker, tree, &host, &tactics, mode));
        let made = match antt_terms::store::catch_resource_limit(run) {
            Ok(Ok(made)) => made,
            Ok(Err(met)) => at_a_limit(antt_refiner::limit_of(met)),
            Err(met) => at_a_limit(limit(Limit::of(met.resource))),
        };
        host.el().borrow_mut().door.dear_calls = tactics.dearest(tree);
        if made.broke.is_empty() {
            cores.lock().expect("no panic").push((thread, worker));
        }
        made
    }

    pub(super) fn put(&mut self, part: &Part) -> Answer {
        let began = std::time::Instant::now();
        let (mut cost, mut nodes) = (TaskCost::default(), Vec::new());
        // (the arena can fill wherever terms are made for the part)
        let stack = self.globals.limits().stack;
        let said = outside_a_task(stack, |_| match (&part.what, &self.ahead.turn) {
            (What::Question(_), _) => {
                let said = self.ask(part, &mut cost, &mut nodes);
                self.door.keep_the_reads(&said);
                self.told_here(said)
            }
            // (the holder's type is held to the promised one, and these two follow from it)
            (_, ahead::Turn::OnAHand(it, _))
                if let Some(k) = [0, 2].iter().position(|k| it.names()[*k] == part.name) =>
            {
                cost = it.took[k].clone();
                Ok(true)
            }
            _ => {
                #[cfg(test)]
                self.cx().fault_here(FaultAt::Decoding, &part.name);
                let holds = matches!(part.what, What::Def(Role::Holder | Role::HolderOfAForm));
                let how = [holds, std::mem::replace(&mut self.door.held, holds)];
                let shares = matches!(part.what, What::Def(_));
                #[cfg(antt_second_reading)]
                let shares =
                    shares && !crate::second_reading::acts(crate::second_reading::Flip::Share);
                let shares = (shares && !self.ahead.is_drawn()).then_some((&mut self.shares, how));
                let read = parts::read(&self.globals, &part.bytes, &part.name, shares, &mut nodes);
                let said = self.put_read(part, read.expect("the core puts parts"), &mut cost);
                self.door.keep_the_reads(&said);
                let (fields, formers) = &self.door.lent;
                self.told_here_of(said, crate::elab::Lent { fields, formers })
            }
        });
        let said = said.and_then(|it| it);
        #[cfg(test)]
        let said = match self.cx().faulted(FaultAt::Door, &part.name) {
            true => Err(Refusal::new(
                antt_terms::ErrorKind::TypeMismatch,
                "a test's refusal",
            )),
            false => said,
        };
        match part.what {
            What::Def(Role::Projection | Role::Derived) => self.door.generated += cost.steps,
            _ => self.door.took = self.door.took.and(&cost),
        }
        let micros = began.elapsed().as_micros() as u64;
        self.door.micros += micros;
        let its = |it: &&mut (String, _, _)| {
            (part.name.strip_prefix(&it.0))
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        match self.door.of_members.iter_mut().find(its) {
            Some((_, took, all)) => (*took, *all) = (took.and(&cost), *all + micros),
            None => self.door.of_the_first = self.door.of_the_first.and(&cost),
        }
        // (a tactic goes on from a no, whose reads are listed)
        // (and nothing goes on from the audit's question, whatever the answer; that build takes a tactic's for one too, and the other builds hold what is cached after those)
        let audits =
            cfg!(antt_audit_comparisons) && matches!(part.what, What::Question(About::Proof));
        if !audits
            && !matches!(
                (&said, &part.what),
                (Ok(true), _) | (_, What::Question(About::Proof))
            )
        {
            self.recorder.keep_no_refusal();
        }
        match said {
            Ok(true) => Answer::Yes,
            Ok(false) => Answer::Differ,
            Err(mut no) => {
                if no.kind == antt_terms::ErrorKind::UnknownDefinition
                    && !audits
                    && self.names_what_is_not_in_view(part, &nodes)
                {
                    (no.kind, no.limit) = (
                        antt_terms::ErrorKind::ResourceLimit,
                        Some(antt_terms::store::Resource::Body),
                    );
                }
                if let What::Def(role) = part.what {
                    let mut listed = self.door.auxiliary.clone();
                    self.print_the_auxiliaries(listed.iter_mut(), || self.place_here());
                    self.door.listed_at_a_refusal = listed;
                    let again = no.kind == antt_terms::ErrorKind::DuplicateDefinition;
                    let helper = cuts(&part.name)
                        .next()
                        .filter(|it| !matches!(it.1, names::Made::Symbol(_)));
                    if let (true, Some((of, ..))) = (again && role != Role::Declared, helper) {
                        let of = crate::names::shown(self.table.home.short(of));
                        no.message = format!("`{of}` is declared twice: rename or remove one");
                    }
                }
                // (the author has not seen the name of what holds the body)
                if let (What::Def(Role::Holder), Some(its)) =
                    (&part.what, MadeSegment::Unfolding.above(&part.name))
                {
                    no.message = no
                        .message
                        .replace(&format!("`{}`", part.name), &format!("`{its}`"));
                }
                let told = finding::Said(self.door.said.len() as u32);
                let (kind, met) = (no.kind, no.limit);
                let named = |it: &&(u32, _)| nodes.get(it.0 as usize) == no.term.as_ref();
                let at = part.places.iter().find(named).map(|it| it.1);
                self.door.said.push(no);
                match met {
                    Some(met) => {
                        // (another run of the group may yet be admitted)
                        if !audits {
                            self.recorder.a_run_stopped_at(Limit::of(met));
                        }
                        Answer::Limit(limit(Limit::of(met)), told)
                    }
                    None => Answer::No(kernel_kind(kind), told, at),
                }
            }
        }
    }

    /// Of a check by the kernel that a limit stopped: the definitions that it had unfolded and whose bodies hold a recursion, five at most, those whose first unfolding came last. It counts nothing by definition.
    /// The search is bounded, for each definition and for all.
    pub(super) fn what_the_kernel_unfolded(&self) -> String {
        use antt_terms::globals::ItemRef;
        use antt_terms::trace::{Read, ReadKind};
        const HOLD: &str = "whose bodies as compiled hold a recursion";
        const LOOKS: [usize; 2] = [50_000, 400_000];
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
        let body = |it: &Read| match (it.kind, it.item()) {
            (ReadKind::Body, ItemRef::Def(d)) => Some(d),
            _ => None,
        };
        let bodies = || self.door.read_at_a_limit.reads.iter().filter_map(body);
        let (read, mut all) = (bodies().collect(), Vec::<String>::new());
        let [at_one, mut left] = LOOKS;
        for d in bodies().rev() {
            if all.len() > 5 || left == 0 {
                break;
            }
            let looks = std::cell::Cell::new(at_one);
            if let Some(whole) = seen.def_read(d).map(|it| it.name)
                && !whole.starts_with(NATIVE_MODULE_PREFIX)
                && !crate::elab::seen::is_a_part(whole)
                && ![".below", ".rec_below"]
                    .iter()
                    .any(|it| seen.is_a_data_types(whole, it))
                && seen.recurses(d, &read, &looks)
            {
                // (what holds a function's body goes by the function's name)
                let function = |it| cuts(it).next().map_or(it, |it| it.0);
                let (its, of) = (|it| crate::names::shown(function(it)), function(whole));
                let of = match (seen.definition_met(of), seen.texts(of).next()) {
                    (Some(it), _) if seen.is_written_nowhere_here(it) => seen.out_of_reach_mark(of),
                    (_, Some(here)) => its(here).into(),
                    _ => crate::names::shown(&seen.short_or_through(of)).into(),
                };
                let name = match cuts(whole).filter(|it| it.1 == names::Made::Where).last() {
                    Some((.., own)) => {
                        format!("`{}` (in a `where` block of `{of}`)", its(&own[1..]))
                    }
                    None => format!("`{of}`"),
                };
                if !all.contains(&name) {
                    all.push(name);
                }
            }
            left = left.saturating_sub(at_one - looks.get());
        }
        let (n, mut last) = (all.len(), Vec::from_iter(all.into_iter().take(5).rev()));
        let Some(end) = last.pop() else {
            return String::new();
        };
        let said = match n {
            1 => format!("{end}, whose body as compiled holds a recursion"),
            ..=5 => format!("{} and {end}, {HOLD}", last.join(", ")),
            _ => format!(
                "more than five definitions {HOLD}, last {} and {end}",
                last.join(", ")
            ),
        };
        format!(" — the kernel had unfolded {said}")
    }

    /// The kernel does not know a definition that the part names. If it is another group's, it lies in a body that another thread has checked and
    /// not yet published, and the run stops as at a body that has not come.
    #[cold]
    fn names_what_is_not_in_view(&self, part: &Part, nodes: &[TmId]) -> bool {
        use antt_terms::syntax::Tm;
        let gone = |t: &TmId| match self.globals.terms().get(*t) {
            Tm::Def(d, _) | Tm::CofSym(d) if self.globals.def(d).is_none() => Some(d),
            _ => None,
        };
        let gone = nodes.iter().find_map(gone);
        if let Some((_, name)) = self.door.given.iter().find(|it| Some(it.0) == gone) {
            panic!(
                "what antt made for the kernel ({:?} `{}`) names `{name}`, which it has withdrawn or never handed over",
                part.what, part.name
            );
        }
        gone.is_some()
    }

    fn put_definition(
        &mut self,
        (part, id, levels): (&Part, u32, &[&str]),
        (kind, ty, body): (u8, TmId, Option<TmId>),
        cost: &mut TaskCost,
    ) -> Result<Option<DefId>, antt_terms::Error> {
        match &self.ahead.turn {
            ahead::Turn::OnAHand(promised, _) if id == promised.held.0 => {
                assert_eq!(kind, 0, "a promise is kept by a body");
                let number = promised.number;
                self.globals.set_unfold_rank(number + 1);
                let kept = self.globals.keep(cost, ty, body);
                self.ahead.type_was_not_taken |= kept.is_err() && *cost == TaskCost::default();
                (self.table).number_on_a_hand(&mut self.globals, number, true);
                self.door.kept = self.door.marks.len();
                let asked = Asked::Def(&part.name, ty, body);
                return kept
                    .map(Some)
                    .map_err(|no| self.in_words(part, no, levels, asked));
            }
            _ => {}
        }
        let name = &*part.name;
        let may = match (kind, &part.what) {
            (1, What::Def(Role::Declared)) => self.door.may_assume[0],
            (1, What::Def(role)) => *role == Role::Assumed && self.door.may_assume[1],
            (4, _) => matches!(self.ahead.turn, ahead::Turn::Promising(_)),
            _ => true,
        };
        assert!(
            may && name.starts_with(&*self.kernel_prefix),
            "internal error: `{name}` was to be admitted with no body, or in another module; this is a bug in antt: please report this"
        );
        self.number();
        let g = &mut self.globals;
        g.next_is(0, id);
        let d = match (kind, body) {
            (0, Some(body)) => g.add_definition_with_cost(cost, name, levels, ty, body),
            (1, _) => g.add_assumed_definition_with_cost(cost, name, levels, ty),
            (2, _) => g.add_sealed_definition(cost, name, levels, ty),
            (3, _) => g.add_symbol(cost, name, ty),
            _ => g.add_owing(cost, name, levels, ty),
        };
        let asked = Asked::Def(name, ty, body.filter(|_| kind == 0));
        let d = d.map_err(|no| self.in_words(part, no, levels, asked))?;
        if let ahead::Turn::Promising(_) = self.ahead.turn {
            (self.door.promised).push((d, name.into(), cost.clone()));
        }
        Ok(Some(d))
    }

    /// The kernel's no of what it was `asked`, with the place and the words that the rules give on values, if the part wants them.
    #[cold]
    fn in_words(
        &self,
        part: &Part,
        no: antt_terms::Error,
        levels: &[&str],
        asked: Asked<'_>,
    ) -> antt_terms::Error {
        use crate::values::read::Reader;
        use antt_terms::error::Part::Words;
        use antt_terms::store::{Limits, Resource::Body};
        if !no.is_unworded() {
            return no;
        }
        let plain = format!("the kernel refuses this ({:?})", no.kind);
        if !part.worded {
            return no.worded(vec![Words(plain)], None);
        }
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
        let limits = self.globals.limits();
        let limits = match asked {
            Asked::Declared(..) => limits,
            _ => limits.with_max_steps(limits.max_steps.min(Limits::STEPS_FOR_WORDS)),
        };
        let levels = Vec::from_iter(levels.iter().map(|&it| it.into()));
        let find = |r: &mut Reader<'_, '_>| r.refusal_of(no.kind, &levels, asked);
        let ended = crate::values::to_be_shown(seen, limits, find);
        let why = match ended.found {
            Ok(Some(found)) => return no.as_found(found),
            Err(Some(met)) if met.resource == Body => {
                return antt_terms::globals::limit_error(met);
            }
            // (it may say what scope and shape tell)
            _ if matches!(asked, Asked::Declared(..)) => return no,
            Err(Some(_)) => "to say where would take too long",
            _ => "antt could not say where",
        };
        no.worded(vec![Words(format!("{plain}, and {why}"))], None)
    }

    fn declared_in_words(
        &self,
        part: &Part,
        no: antt_terms::Error,
        it: Stated<'_>,
    ) -> antt_terms::Error {
        self.in_words(part, no, &[], Asked::Declared(it, self.globals.limits()))
    }

    fn ask(
        &mut self,
        part: &Part,
        cost: &mut TaskCost,
        nodes: &mut Vec<TmId>,
    ) -> Result<bool, antt_terms::Error> {
        use antt_terms::store::Resource::Body;
        let said = self.globals.judge_written(cost, &part.bytes);
        let said = said.map_err(|no| {
            let internal = no.kind == antt_terms::ErrorKind::Internal;
            if !(no.is_unworded() && (part.worded || internal)) {
                return no;
            }
            let read = parts::read(&self.globals, &part.bytes, "", None, nodes);
            let Some(parts::Part::Judge(_, levels, statement)) = read else {
                panic!("the part is not what it is said to be")
            };
            // (of terms that are handed over, the door says what is wrong with their form, or names what is not in view)
            let by_form = !crate::values::denied::may_tell(no.kind);
            let final_terms = !nodes.iter().any(|it| it.is_scratch());
            match (by_form && final_terms).then(|| self.globals.judge(&levels, statement)) {
                Some(Err(found))
                    if !found.is_unworded() && matches!(found.limit, None | Some(Body)) =>
                {
                    no.as_found(found)
                }
                _ => self.in_words(part, no, &levels, Asked::Judge(statement)),
            }
        })?;
        let (Ok(reads) | Err(reads)) = &said;
        let listed = (self.recorder).kernel(self.table.hashes(&self.globals), reads);
        listed.map_err(antt_terms::globals::limit_error)?;
        Ok(said.is_ok())
    }

    fn put_read(
        &mut self,
        part: &Part,
        read: parts::Part<'_>,
        cost: &mut TaskCost,
    ) -> Result<bool, antt_terms::Error> {
        self.globals.set_home(self.kernel_prefix.len());
        match (&part.what, read) {
            (
                &What::Def(role),
                parts::Part::Def {
                    id,
                    levels,
                    kind,
                    ty,
                    body,
                    ..
                },
            ) => {
                let head = (part, id, &levels[..]);
                let put = self.put_definition(head, (kind, ty, body), cost)?;
                let Some(def) = put.and_then(|d| self.globals.def(d)) else {
                    return Ok(true);
                };
                if role == Role::Holder {
                    self.door.holder = put;
                }
                let short = part
                    .name
                    .strip_prefix(&*self.kernel_prefix)
                    .unwrap_or(&part.name);
                let of = cuts(short).next().map_or(short, |it| it.0);
                let own = (cuts(short).find(|it| it.1 == names::Made::Where))
                    .map_or(short, |it| &it.2[1..]);
                let said = match role {
                    Role::Where => {
                        format!("the `where`-bound function `{}`", crate::names::shown(own))
                    }
                    Role::Shared => format!(
                        "a part of what `{}` was compiled to, kept as a definition of its own because several places refer to it",
                        crate::names::shown(of)
                    ),
                    _ => String::new(),
                };
                let (what, body): (&str, Words) = match role {
                    Role::Declared | Role::Assumed | Role::Symbol => return Ok(true),
                    Role::Projection | Role::Derived | Role::Clauses => return Ok(true),
                    Role::Holder => (AuxReport::THE_BODY, AuxReport::AS_WRITTEN.into()),
                    Role::Twin => (AuxReport::THE_TWIN, AuxReport::AS_WRITTEN.into()),
                    Role::Where | Role::Shared => (&said, self.unprinted()),
                    Role::Call => ("a tactic's call", AuxReport::OF_A_CALL.into()),
                    Role::HolderOfAForm => (AuxReport::THE_FORM, AuxReport::AFTER_IN.into()),
                    Role::Form => (AuxReport::THE_FORMS_CONSTANT, "".into()),
                };
                self.door.auxiliary.push(AuxReport {
                    name: def.name.clone(),
                    what: what.to_string().into(),
                    ty: self.unprinted(),
                    body,
                });
            }
            (What::Data(sorts, cons), parts::Part::Data(id, mut sig)) => {
                assert_eq!(
                    (sig.sorts.len(), sig.cons.len()),
                    (sorts.len(), cons.len()),
                    "a name for each"
                );
                (sig.sorts.iter_mut().zip(sorts)).for_each(|(s, name)| s.name.clone_from(name));
                (sig.cons.iter_mut().zip(cons)).for_each(|(c, name)| c.name.clone_from(name));
                self.globals.next_is(1, id);
                let added = self.globals.add_data_with_cost(cost, &sig);
                let its = Stated::Data(antt_terms::syntax::DataId(id), &sig);
                let id = added.map_err(|no| self.declared_in_words(part, no, its))?;
                self.door.data = Some((id, sig));
            }
            (What::Record, parts::Part::Record(id, sig)) => {
                self.globals.next_is(2, id);
                let added = self.globals.add_record_with_cost(cost, &sig);
                added.map_err(|no| self.declared_in_words(part, no, Stated::Record(&sig)))?;
            }
            _ => panic!("the part is not what it is said to be"),
        }
        Ok(true)
    }

    /// Elaborates the group, hands it to the kernel, enters its names and reports it.
    #[inline(never)]
    pub(super) fn elaborate(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        enter: &mut Enter<'_>,
    ) {
        let ask = match self.ahead.turn {
            _ if declared.ahead => Ask::UpToTheOpen,
            ahead::Turn::Promising(_) => Ask::Statement,
            _ => Ask::Whole,
        };
        let mut probes = Probes::of(&[group]);
        let functions = matches!(members_of(group)[0].kind, ScopedKind::Function { .. });
        let judges = functions && ask == Ask::Whole && !probes.at.is_empty();
        #[cfg(antt_second_reading)]
        let alone = self.read_alone(tk, (group, ask));
        let mut ran = match judges {
            true => self.with_bare_probes((tk, group), &mut probes, None).1,
            false => self.run(tk, group, ask, self.allow_holes),
        };
        #[cfg(antt_second_reading)]
        self.read_without_flips(tk, (group, ask), &mut ran, alone);
        if judges {
            self.judge_by_the_core(tk, scope, group, &mut probes, &mut ran);
        }
        if let ScopedKind::Mutual(_) = group.kind {
            declared.was_ahead(tk, group);
        }
        self.take(tk, scope, (group, ask), ran, enter);
    }

    /// A function's signature, read with no body in sight, or why it is refused so. (Not one with an `unfold … in`, whose constants are its run's.)
    #[cfg(antt_second_reading)]
    fn read_alone(
        &mut self,
        tk: Toks<'_>,
        (group, ask): (&Scoped, Ask),
    ) -> Option<Result<TmId, Option<ElabError>>> {
        use crate::second_reading::{Flip, acts};
        let ScopedKind::Function { ty, .. } = group.kind else {
            return None;
        };
        let headers = group.modules.iter().flat_map(|it| &it.1).map(|b| b.ty);
        let plain = group
            .ast
            .unfolded_below(&Vec::from_iter(headers.chain([ty])))
            .is_empty();
        (ask == Ask::Whole && plain && !group.sealing.bundle && acts(Flip::Alone)).then_some(())?;
        self.globals.begin_group();
        let alone = self.signature_by_the_core(tk, group);
        let pretype = |e: &ElabError| {
            (e.message.matter()).is_some_and(|it| it.code() == "type-of-an-axiom-is-a-pretype")
        };
        let read = match alone.kernel {
            KernelRef::Def(d) => Some(Ok(self.globals.def(d).expect("admitted").ty)),
            // (an `abbrev` may leave levels to its body)
            _ if !group.sealing.opaque && alone.report.errors.is_empty() => None,
            // (only a definition may have a pretype)
            _ if alone.report.errors.iter().any(pretype) => None,
            _ => Some(Err(alone.report.errors.first().cloned())),
        };
        self.globals.end_group(false);
        read
    }

    /// If only a run without the flips ends clean, that one is kept, so that one fall does not hide what rests on it.
    #[cfg(antt_second_reading)]
    fn read_without_flips(
        &mut self,
        tk: Toks<'_>,
        (group, ask): (&Scoped, Ask),
        kept: &mut Ran,
        alone: Option<Result<TmId, Option<ElabError>>>,
    ) {
        use crate::second_reading as second;
        let clean = |it: &Ran| it.told.result.is_ok() && it.told.unsolved.is_empty();
        let first = &members_of(group)[0];
        let name = self.cx().kernel_name(&group_name(tk, first));
        if !clean(kept)
            && second::some_act_in_a_run()
            && matches!(first.kind, ScopedKind::Function { .. })
        {
            let turned = std::mem::replace(
                kept,
                second::without(|| self.run(tk, group, ask, self.allow_holes)),
            );
            if clean(kept) {
                second::fell(&name, turned.told.result.as_ref().err());
            }
        }
        match (alone, kept.rows.first().map(|it| it.0)) {
            (Some(Ok(ty)), Some(KernelRef::Def(d) | KernelRef::Sealed(d))) => {
                second::alone(&self.globals, d, ty)
            }
            (Some(Err(why)), Some(KernelRef::Def(_) | KernelRef::Sealed(_)))
                if kept.told.goals.is_empty() =>
            {
                second::fell(&name, why.as_ref())
            }
            _ => {}
        }
    }

    /// A function's group through the core and the kernel's door; nothing is entered or reported.
    pub(super) fn function_by_the_core(&mut self, tk: Toks<'_>, group: &Scoped) -> FunctionOutcome {
        let ran = self.run(tk, group, Ask::Whole, self.allow_holes);
        self.outcome(tk, group, ran)
    }

    /// The function by its signature alone, as a definition with no body.
    pub(super) fn signature_by_the_core(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
    ) -> FunctionOutcome {
        #[cfg(not(antt_second_reading))]
        assert!(
            self.allow_holes,
            "a signature stands where holes are allowed"
        );
        let mut alone = group.clone();
        alone.sealing = crate::scope::Sealing {
            opaque: true,
            axiom: true,
            ..Default::default()
