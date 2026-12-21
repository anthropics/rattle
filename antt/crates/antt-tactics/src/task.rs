// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A task into a machine of its own, and the answer out of it.

use crate::list::{Entry, Given, Head, Is, Read};
use crate::no::{Class, Fields, No, Part, Res};
use crate::tc::Tc;
use crate::{Code, Made};
use antt_refiner::{Items, Solver, limit_of};
use antt_tree::call::{self as c, Answer, Around, Follows, Said, Tactic, Task};
use antt_tree::finding::Kind;
use antt_tree::looks::Looks;
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::{self, CallId, Item, TmId};
use antt_tree::{Place, Tree};
use antt_values::{
    Cx, FIRST_BLANK, Lenv, Levels, Limit, Limits, Machine, Map, Node, Session, Stopped, Tm, Val,
    Worker, Writer,
};
use std::sync::Mutex;

/// How deep the computations of one call may nest.
const NESTING: u32 = 306_000;
/// How many steps the work of one call may take.
pub const CEILING: u64 = 10_000_000;
/// The most that `steps n` can make of it. It lies under the default step limit, so a call that takes it all is refused.
pub const MOST_STEPS: u64 = 32_000_000;

/// antt's tactics, for the calls of one group.
pub struct Tactics<'a> {
    pub looks: &'a dyn Looks,
    pub session: &'a Session,
    /// those that no call of any thread uses now
    pub idle: &'a Mutex<Vec<Worker>>,
    pub rows: &'a Rows,
}

/// The machines on which the next calls of rows go on, by the rows' numbers.
#[derive(Default)]
pub struct Rows(std::cell::RefCell<Vec<(u32, Worker)>>);

impl Tactics<'_> {
    /// `work` where the call stands, with the task's terms by their numbers.
    pub fn inside<T>(
        &self,
        task: &Task,
        work: impl for<'h> FnOnce(&mut Machine<'h>, Cx, &Loaded) -> T,
    ) -> Result<T, Stopped> {
        let work = |m: &mut Machine| {
            let (cx, terms) = context(m, self.looks, &mut Solver::default(), task);
            work(m, cx, &terms)
        };
        self.reading(task, None, work).0
    }

    /// With what was read, and what was said if it broke.
    fn reading<T>(
        &self,
        task: &Task,
        row: Option<u32>,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> (Result<T, Stopped>, Vec<(u8, u32)>, String) {
        let kept = row.and_then(|row| self.of_the_row(row));
        let goes_on = kept.is_some();
        let idle = || self.idle.lock().expect("no panic").pop();
        let mut worker = (kept.or_else(idle)).unwrap_or_else(|| Worker::new(self.session));
        if !worker.has_room() {
            let no_room = Err(Stopped::Limit(Limit::Memory));
            return (no_room, Vec::new(), String::new());
        }
        let (steps, bytes, floor) = task.room;
        let limits = Limits {
            steps,
            bytes,
            floor,
        };
        let mut may_go_on = false;
        let work = |m: &mut Machine| {
            (m.keeps_folded, m.meter.all_counts) = (true, true);
            (m.leaves_matches, m.by_identity) = (true, true);
            m.meter.nests_at_most(NESTING);
            let done = m.catch(|m| {
                self.looks.passes(antt_tree::looks::Door::Task);
                // (two elements of an empty type are told apart, but where a tactic says otherwise)
                m.by_spelling(work)
            });
            let mut reads = Vec::new();
            m.reads_so_far(|what, id| reads.push((what, id)));
            if let Some(it) = m.felt() {
                self.looks.felt(limit_of(it));
            }
            // (something is to be held only in test builds)
            let all = m.to_be_held(true);
            let held = |m: &mut Machine| {
                assert!(
                    m.are_held(all).is_some(),
                    "antt hit a bug while writing out this tactic's term. State the step as a lemma or write the term, and please report it"
                );
            };
            let done = done.and_then(|it| m.catch(held).map(|()| it));
            let said = m.broke.drain(..).next_back().unwrap_or_default();
            // (the numbers of blanks begin anew with each task)
            may_go_on = done.is_ok() && m.blanks_made() == [0; 2] && !m.is_spoiled();
            match self.looks.has_read(&reads) {
                true => (done, reads, said),
                false => (Err(Stopped::Limit(Limit::Body)), reads, said),
            }
        };
        let done = match goes_on {
            true => worker.go_on(&Items(self.looks), limits, work),
            false => worker.task_kept(&Items(self.looks), limits, work),
        };
        match row.filter(|_| may_go_on) {
            Some(row) => self.rows.0.borrow_mut().push((row, worker)),
            None if matches!(done.0, Err(Stopped::Broke)) => {}
            None => self.rests(worker),
        }
        done
    }

    fn of_the_row(&self, row: u32) -> Option<Worker> {
        let mut kept = self.rows.0.borrow_mut();
        let k = kept.iter().rposition(|it| it.0 == row)?;
        Some(kept.swap_remove(k).1)
    }

    fn rests(&self, mut worker: Worker) {
        worker.rest();
        self.idle.lock().expect("no panic").push(worker);
    }

    /// What its calls have computed is needed no more.
    pub fn row_ends(&self, row: u32) {
        if let Some(it) = self.of_the_row(row) {
            self.rests(it);
        }
    }
}

impl Tactics<'_> {
    /// `at`: the call's place. A refusal comes with its words.
    /// A call that asks for more steps than its default, and finds nothing, is made a second time, with more. If it is refused in another
    /// way, and has put off a last try, it is made as at its default.
    /// If it is not tried, one more run seeks advice; it meets the same bounds.
    pub fn answer(
        &self,
        call: (&Tree, CallId, Place),
        code: (&Tactic, &Code),
        task: &Task,
        around: &mut dyn Around,
    ) -> Answer {
        let (stands, [moved, left_out]) = (task.stands, [false; 2].map(std::cell::Cell::new));
        let tried = stands.seeks || stands.tried || stands.in_a_try;
        let mut run = Run {
            advice: stands.seeks,
            refused: false,
            second: false,
            raised: false,
            left_out: &left_out,
        };
        let row = if tried { around.row() } else { None };
        let mut said = self.once(call, code, (task, row, run), (around, &moved));
        let looked = |no: &c::No| no.looked && no.code != TOO_DEEP;
        if let Said::No(no) = &said.said
            && (looked(no) || left_out.get())
            && !no.goal_fails
            && steps_asked(call.0, call.1, code.1).is_some_and(|it| has_two_courses(code.0, it))
            && !stands.follows.any(Follows::A_WORD)
            && !moved.get()
        {
            (run.second, run.raised) = (true, looked(no));
            // (each run has the limit to itself)
            around.advice_took(said.steps);
            let again = self.once(call, code, (task, None, run), (around, &moved));
            let first = std::mem::replace(&mut said, again);
            // (if the last tries don't serve, the first refusal stands: it tells of the steps that were asked for)
            if !(run.raised || moved.get()) && matches!(said.said, Said::No(_)) {
                (said.said, said.notes, run.second) = (first.said, first.notes, false);
            }
        }
        // (a refusal that names something open may yet be waited out)
        if let Said::No(no @ c::No { open: None, .. }) = &said.said
            && no.wants_advice()
            && !tried
            && !moved.get()
        {
            (run.advice, run.refused) = (true, true);
            let advised = self.once(call, code, (task, None, run), (around, &moved));
            around.advice_took(advised.steps);
            said = said.with_the_words_of(advised);
        }
        said
    }

    /// One run of the call. `moved` is set if the core is asked something that changes it: no other run may follow then.
    fn once(
        &self,
        (tree, call, at): (&Tree, CallId, Place),
        (row, code): (&Tactic, &Code),
        (task, of_a_row, run): (&Task, Option<u32>, Run),
        (around, moved): (&mut dyn Around, &std::cell::Cell<bool>),
    ) -> Answer {
        let (stopped, wants) = (std::cell::Cell::new(None), std::cell::Cell::new(false));
        let work = |m: &mut Machine| {
            let (call, around) = (
                (call, at, row, code),
                &mut Outside {
                    around,
                    stopped: &stopped,
                    moved,
                    wants: &wants,
                },
            );
            answer(m, (tree, self.looks), call, (task, run), around)
        };
        let (done, reads, said) = self.reading(task, of_a_row, work);
        if let Some(it) = stopped.take() {
            std::panic::resume_unwind(it)
        }
        around.unfolded(&mut reads.iter().filter(|it| it.0 == 1).map(|it| it.1));
        let answer = done.unwrap_or_else(|stopped| Answer {
            said: match stopped {
                Stopped::Limit(it) => Said::Limit(limit_of(it)),
                Stopped::Broke => std::panic::resume_unwind(Box::new(said)),
            },
            notes: Vec::new(),
            steps: 0,
        });
        let wants = wants.get() && self.looks.has_read(&reads);
        let is_felt = run.advice && !(wants || around.begins_anew(0));
        // (the first answer then stands without the advice)
        if let (Said::Limit(met), true) = (&answer.said, is_felt) {
            self.looks.felt(*met);
        }
        answer
    }
}

#[derive(Clone, Copy)]
struct Run<'a> {
    /// it seeks advice; for a refusal that has been given
    advice: bool,
    refused: bool,
    /// no other course follows
    second: bool,
    /// all bounds are raised as far as the call asks
    raised: bool,
    /// for [`Tc::left_out`], as the run leaves it
    left_out: &'a std::cell::Cell<bool>,
}

/// The steps that the call asks for, and the default. A default below the ceiling is that of one search among several.
fn steps_asked(tree: &Tree, call: CallId, code: &Code) -> Option<[u64; 2]> {
    let (k, mut written) = (code.steps?, tree[tree[call].options].iter());
    let asked = written.find(|it| it.0 as usize == k).map(|it| it.1);
    let usual = code.options[k];
    let most = MOST_STEPS * usual.min(CEILING) / CEILING;
    Some([asked.unwrap_or(usual).min(most), usual])
}

/// A match settles an entry's blanks, so a call that matches is made once.
fn has_two_courses(row: &Tactic, [asked, usual]: [u64; 2]) -> bool {
    asked > usual && !row.matches
}

const TOO_DEEP: &str = "tactic-nested-too-deep";

/// What stops the core while the task asks it is kept here, and ends the task by a limit that no tactic takes for its own.
struct Outside<'a> {
    around: &'a mut dyn Around,
    stopped: &'a std::cell::Cell<Option<Box<dyn std::any::Any + Send>>>,
    moved: &'a std::cell::Cell<bool>,
    /// it asked for hypotheses that weren't handed over, and ends by `Limit::Body` for that alone
    wants: &'a std::cell::Cell<bool>,
}

impl Outside<'_> {
    fn asked<T>(&mut self, ask: impl FnOnce(&mut dyn Around) -> T) -> T {
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ask(self.around)));
        done.unwrap_or_else(|it| {
            self.stopped.set(Some(it));
            antt_values::limit::limit(Limit::Body)
        })
    }
}

impl Around for Outside<'_> {
    fn withholds(&self, entry: u32) -> bool {
        self.around.withholds(entry)
    }

    fn begins_anew(&self, spent: u64) -> bool {
        self.around.begins_anew(spent)
    }

    fn hands_the_hypotheses(&self) -> bool {
        let handed = self.around.hands_the_hypotheses();
        self.wants.set(!handed);
        handed
    }

    fn bars_the_hypotheses(&self) -> bool {
        self.around.bars_the_hypotheses()
    }

    fn has_a_value_to_come(&self, entry: u32) -> bool {
        self.around.has_a_value_to_come(entry)
    }

    fn follows(&self) -> Follows {
        self.around.follows()
    }

    fn hovers(&self) -> bool {
        self.around.hovers()
    }

    fn has_a_hole(&self) -> bool {
        self.around.has_a_hole()
    }

    fn was_read_as(&mut self, name: TmId, left_out: u32, both: &c::Terms) {
        self.asked(|it| it.was_read_as(name, left_out, both))
    }

    fn advises(&self) -> bool {
        self.around.advises()
    }

    fn look_up(&mut self, ty: &c::Terms) -> Option<c::Terms> {
        self.asked(|it| it.look_up(ty))
    }

    fn settle(&mut self, entry: TmId, found: &c::Terms, last: bool) -> Option<c::Terms> {
        self.moved.set(true);
        self.asked(|it| it.settle(entry, found, last))
    }

    fn is_a_term(&mut self, name: TmId) -> bool {
        self.moved.set(true);
        self.asked(|it| it.is_a_term(name))
    }

    fn holds(&mut self, proof: &c::Terms) -> Option<bool> {
        self.asked(|it| it.holds(proof))
    }

    fn check(&mut self, text: TmId, ty: &c::Terms) -> Option<c::Terms> {
        self.moved.set(true);
        self.asked(|it| it.check(text, ty))
    }
}

/// The task's terms, by their numbers.
pub struct Loaded(antt_values::Map<u32, Tm>);

impl Loaded {
    pub fn of(
        m: &mut Machine,
        nodes: &[u8],
        each_root: impl FnOnce(&mut dyn FnMut(&mut u32)),
    ) -> Loaded {
        let mut roots = Vec::new();
        each_root(&mut |root| roots.push(*root));
        let terms = m.terms_from(nodes, &roots).expect("terms");
        Loaded(roots.into_iter().zip(terms).collect())
    }

    pub fn at(&self, root: u32) -> Tm {
        self.0[&root]
    }
}

/// The call's context. What is open outside becomes the first blanks and level blanks of the task.
fn context(m: &mut Machine, looks: &dyn Looks, solver: &mut Solver, task: &Task) -> (Cx, Loaded) {
    let mut terms = Loaded::of(m, &task.nodes, |f| task.clone().each_root(f));
    let symbols = task.symbols.iter().map(|&p| m.symbol_id(p)).collect();
    let held = m.held_of(symbols);
    let mut cx = Cx::empty(Lenv::new(Levels::NONE, held));
    if task.levels.1 > 0 {
        let (declared, open) = task.levels;
        (0..open).for_each(|_| _ = solver.level(m, looks, Default::default()));
        let blank = |p: u32| {
            Some(
                p.checked_sub(declared)
                    .filter(|k| *k < open)
                    .map_or(p, |k| FIRST_BLANK + k),
            )
        };
        terms.0 = (terms.0.sorted().into_iter())
            .map(|(&root, &t)| (root, with_levels(m, t, &blank)))
            .collect();
    }
    for it in &task.open {
        let ty = m.eval_in(cx.env, terms.at(it.ty));
        solver.blank(m, looks, (cx, ty), it.at, false);
    }
    // (what is open outside the call is rigid to it)
    m.freeze();
    const A_GLANCE: u64 = 1 << 14;
    let dead = vec![Val::DEAD; task.entries.len()];
    // (what is out of sight has a type that equals no other)
    let lowest = m.level_nat(0);
    let unseen = m.var(crate::tc::RIGID as usize - 1, m.universe_at(lowest));
    for (it, l) in task.entries.iter().zip(0..) {
        let later = &dead[l..];
        let ty = (it.ty).map_or(unseen, |ty| m.eval_with(cx.env, later, terms.at(ty)));
        cx = match it.value {
            Some(value) => {
                // (a small term may compute for long: a successor asks whether it stands on a numeral)
                let (env, value) = (cx.env, terms.at(value));
                let value = (m.within(A_GLANCE, |m| m.later_with(env, later, value)))
                    .unwrap_or_else(|| m.put_off_with(env, later, value));
                m.define(cx, ty, value)
            }
            None => m.assume(cx, ty).0,
        };
        for &(_, face) in task.faces.iter().filter(|it| it.0 as usize == l + 1) {
            let face = m.eval_with(cx.env, &later[1..], terms.at(face));
            let clause = m.clauses(face).next().expect("a face of the call's branch");
            cx = m.under(cx, clause);
        }
    }
    (cx, terms)
}

fn given(tc: &mut Tc, call: CallId, task: &Task, terms: &Loaded) -> Given {
    let (tree, mut all) = (tc.tree, Given::default());
    all.shape = tree[call].shape;
    let count = std::cell::Cell::new(task.open.len() as u32);
    let levels = std::cell::Cell::new(task.levels.0 + task.levels.1);
    let read = |text: TmId, it: &c::Read| Read {
        text,
        first: count.replace(count.get() + it.blanks.len() as u32),
        first_level: levels.replace(levels.get() + it.levels),
        blanks: it
            .blanks
            .iter()
            .map(|b| (terms.at(b.ty), b.at, b.stands))
            .collect(),
        levels: it.levels,
        term: terms.at(it.term),
        ty: terms.at(it.ty),
        in_brackets: it.in_brackets.clone(),
    };
    let texts = tree[tree[call].args].iter().map(|&text| (text, false));
    for (arg, (text, own)) in task
        .args
        .iter()
        .zip(texts.chain(tree[call].own.map(|text| (text, true))))
    {
        let listed = match arg {
            c::Arg::Rest => {
                all.rests.push(text);
                continue;
            }
            c::Arg::Subject(it) => {
                all.subjects.push(read(text, it));
                tc.pattern_level(levels.get() - tc.first_pattern);
                continue;
            }
            c::Arg::List(listed) => listed,
        };
        let level = |tc: &Tc, root| match tc.m.node(terms.at(root)) {
            Node::Type(l) => l,
            _ => unreachable!("a level is handed as its universe"),
        };
        let entry = |it: &c::Listed| Entry {
            text: it.text,
            whole: it.whole,
            at: tree.at(it.text),
            back: it.back,
            by: it.by,
            is: match &it.is {
                c::Is::Name(heads) if heads.is_empty() => Is::Name(tc.plain_heads(it.text)),
                c::Is::Name(heads) => Is::Name(Vec::from_iter(heads.iter().map(|head| Head {
                    item: head.item,
                    levels: head.levels.iter().map(|&l| level(tc, l)).collect(),
                    args: head.args.iter().map(|&t| terms.at(t)).collect(),
                }))),
                c::Is::Where(f, term) => {
                    Is::Where(read(it.text, f), term.as_ref().map(|t| read(it.text, t)))
                }
                c::Is::Term(term) => Is::Term(read(it.text, term)),
            },
        };
        let entries = listed.iter().map(entry).collect();
        match own {
            true => all.own = entries,
            false if all.list.is_some() => all.more.push(entries),
            false => {
                (all.list, all.list_at, all.list_text) = (Some(entries), tree.at(text), Some(text))
            }
        }
    }
    tc.pattern_level(levels.get() - tc.first_pattern);
    all
}

fn answer(
    m: &mut Machine,
    (tree, looks): (&Tree, &dyn Looks),
    (call, at, row, code): (CallId, Place, &Tactic, &Code),
    (task, run): (&Task, Run),
    around: &mut dyn Around,
) -> Answer {
    let mut solver = Solver::default();
    let (cx, terms) = context(m, looks, &mut solver, task);
    let (written, only) = (
        task.in_reach(tree),
        row.shapes[tree[call].shape as usize].only,
    );
    let mut options = code.options.clone();
    (tree[tree[call].options].iter()).for_each(|&(k, n)| options[k as usize] = n);
    let steps = steps_asked(tree, call, code);
    let more = steps.filter(|&it| has_two_courses(row, it));
    let more_steps = Follows::MORE_STEPS * u8::from(more.is_some() && !run.second);
    // (left out, so that a call has to ask: the no of one that didn't ask is kept for the next reading too)
    let known = task.stands.follows.0 & !Follows::A_READING;
    let fewer = Follows::A_WORD * u8::from(steps.is_some_and(|[asked, usual]| asked < usual));
    if let (Some(k), true) = (code.steps, run.second) {
        options[k] = code.options[k];
    }
    let ceiling = match steps {
        _ if code.always_ends => u64::MAX,
        Some([asked, CEILING]) if more.is_none() => asked,
        _ => CEILING,
    };
    let mut tc = Tc {
        goal: task
            .goal
            .map_or(Val::NONE, |goal| m.eval_in(cx.env, terms.at(goal))),
        names: task.entries.iter().map(|it| m.name(&it.name)).collect(),
        locals: task.locals.iter().map(|it| m.def_id(it.id)).collect(),
        local_names: task.locals.iter().map(|it| &*it.name).collect(),
        m,
        cx,
        of_the_call: cx,
        entered: 0,
        at,
        name_at: tree[call].name_at,
        options,
        stands: c::Stands {
            unread: task.stands.unread && code.unread,
            follows: Follows(known | more_steps | fewer | Follows::THE_HOST),
            ..task.stands
        },
        by_its_list_alone: only && cx.depth > 0,
        reach: if only { Vec::new() } else { written.clone() },
        written,
        bound: &task.written,
        placed: &task.placed,
        entries: &task.entries,
        tree,
        looks,
        around,
        solver,
        first_pattern: task.levels.0 + task.levels.1,
        outside: task.levels,
        pattern_bounds: Vec::new(),
        rigid: 0,
        look_ups: 0,
        looked_up: Default::default(),
        asks_nothing_new: false,
        refused_a_line: false,
        brackets: Default::default(),
        matcher: Default::default(),
        normals: Default::default(),
        local_rows: &task.locals,
        open: &task.open,
        made: Default::default(),
        clauses: Default::default(),
        reads_texts: false,
        ways: Default::default(),
        unchanged: Default::default(),
        rests: Vec::new(),
        dropped: Vec::new(),
        replaced: Vec::new(),
        notes: Vec::new(),
        asked: Vec::new(),
        underived: None,
        advice: run.advice,
        is_refused: run.refused,
        unadvised: Default::default(),
        left_out: Default::default(),
        met_a_bound: false,
        tries_again: code.tries_again,
        unchecked: false,
        spells: false,
        allowed: 0,
        stretch: more.filter(|_| run.raised),
        told_what_is_open: false,
        hovered: None,
        opened: Vec::new(),
        unsettled: Vec::new(),
        read_as: Vec::new(),
        numbers: Vec::new(),
        level_numbers: Vec::new(),
        origins: Vec::new(),
        level_origins: Vec::new(),
        ceiling: u64::MAX,
        doing: Part::Absent,
        refused: None,
        later: Vec::new(),
    };
    tc.m.lazily = true;
    if let (cx, Some(goal)) = (tc.cx, tc.goal.some()) {
        tc.goal = tc.determined(cx, goal).unwrap_or(goal);
    }
    let given = given(&mut tc, call, task, &terms);
    let list = given.list_text;
    if row.by_hypotheses {
        tc.tells_what_is_open(at);
    }
    let lists_alone =
        (row.shapes[tree[call].shape as usize].takes.iter()).all(|it| *it == c::Takes::List);
    let (began, tolls) = (tc.steps(), std::cell::Cell::new(0));
    let work = || {
        crate::tc::not_too_deep(
            &mut tc,
            |tc| tc,
            |tc| {
                tc.under_the_ceiling(ceiling, |tc| {
                    // (a lower ceiling ends the call and shortens no try, so it chooses nothing)
                    tc.ceiling += CEILING.saturating_sub(ceiling);
                    let done = (code.run)(tc, given);
                    tolls.set(tc.charged() - tc.steps());
                    done
                })
            },
        )
    };
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    let at_its_ceiling = |no: &No| match no.fields.first() {
        Some(&("ceiling", Part::Number(n))) => Some(n as u64),
        _ => None,
    };
    let broke_off = if let Ok(Some(Err(no))) = &done {
        at_its_ceiling(no)
    } else {
        None
    };
    looks.a_call_took(broke_off.unwrap_or(tc.more(tc.steps() - began + tolls.get())));
    let done = match done {
        Ok(done) => done,
        Err(stop) => {
            let Some(&met @ (Limit::Steps | Limit::Bytes | Limit::Stack)) = stop.downcast_ref()
            else {
                std::panic::resume_unwind(stop)
            };
            let doing = vec![("doing", tc.doing.clone()), named(&tc, task, &terms)];
            let steps = tc.m.meter.steps();
            let notes = vec![remark(
                &mut tc,
                task,
                c::Remark::Doing,
                (at, "doing", doing),
            )];
            return Answer {
                said: Said::Limit(limit_of(met)),
                notes,
                steps,
            };
        }
    };
    let called = Part::Item(tree[call].tactic);
    let done = match done {
        Some(done) => done,
        None if let Some(no) = tc.without_words() => Err(no),
        None => Err(
