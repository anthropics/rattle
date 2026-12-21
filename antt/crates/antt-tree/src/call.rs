

















































                        .flat_map(|it| it.levels.iter_mut().chain(&mut it.args))
                        .for_each(&mut *f),
                    Is::Name(heads) => (heads.iter_mut())
                    Is::Term(it) => read(it, f),
                    Is::Where(it, term) => [it].into_iter().chain(term).for_each(|it| read(it, f)),
                    unchecked: true, ..
                    || no.parts.fields.is_empty() =>
                (no.kind, no.code, no.at) = (told.kind, told.code, told.at);
                (no.parts, self.notes) = (told.parts, again.notes)
                .chain(&mut it.body)
                .for_each(&mut *f);
                .into_iter()
                Arg::List(all) => all.iter_mut().for_each(|it| match &mut it.is {
                Arg::Rest => {}
                Arg::Subject(it) => read(it, f),
                continue;
                found.push(entry);
                if told.at == no.at && (told.code == no.code || !(told.looked || no.looked))
                Origin::Blank => false,
                Origin::Generated | Origin::Inserted => true,
                Origin::Written | Origin::Given => names.insert(tree[var].name),
                said,
                Said::Term(Term {
                }),
                }),
            (
            (Said::No(no), Said::No(told))
            (Said::Term(_), Said::Term(_)) => self.notes = again.notes,
            )
            .chain(&mut self.ty)
            .filter(unwritten)
            .flat_map(|it| &mut it.1)
            .for_each(&mut *f);
            .for_each(&mut *f);
            .into_iter()
            .iter_mut()
            .peekable();
            .rev()
            [&mut it.term, &mut it.ty].into_iter().for_each(f);
            [&mut it.ty]
            [term, ty].into_iter().for_each(&mut *f);
            _ => {}
            all.extend(std::iter::from_fn(|| instances.next_if(|l| *l > entry)));
            all.push(entry);
            if seen && !std::mem::replace(&mut taken[entry as usize], true) {
            it.blanks.iter_mut().for_each(|blank| f(&mut blank.ty));
            it.ty.iter_mut().chain(&mut it.value).for_each(&mut *f);
            let seen = match tree[var].origin {
            let Some(entry) = entry else {
            match arg {
            named[entry as usize] = true;
            {
            | (_, said @ Said::Limit(Limit::Body)) => (self.said, self.notes) = (said, again.notes),
            }
            }
            }
            };
            };
        (self.barred.iter()).for_each(|&l| taken[l as usize] = true);
        // An instance variable that no text binds stands behind all that was bound before it. (The list is still the innermost first.)
        ["tactic-broke-off-at-its-ceiling", "tactic-nested-too-deep"].contains(&&*self.code)
        [&mut self.term]
        all
        all.extend(instances);
        all.reverse();
        false
        false
        false
        false
        false
        false
        Follows::default()
        for &(var, entry) in written.iter().rev() {
        for (_, term, ty) in &mut self.dropped {
        for arg in &mut self.args {
        for entry in found {
        for it in &mut self.entries {
        for it in &mut self.locals {
        Kind::named(&self.kind).unwrap_or(Kind::Internal)
        let (mut names, mut found) = (HashSet::new(), Vec::new());
        let (mut taken, mut named) = (vec![false; count], vec![false; count]);
        let count = self.entries.len().max(last.map_or(0, |l| l as usize + 1));
        let last = written.iter().filter_map(|it| it.1).max();
        let mut all = Vec::with_capacity(found.len());
        let mut instances = (0..self.entries.len() as u32)
        let mut written = self.written.clone();
        let read = |it: &mut Read, f: &mut dyn FnMut(&mut Root)| {
        let unwritten = |l: &u32| self.entries[*l as usize].instance && !named[*l as usize];
        match (&mut self.said, again.said) {
        matches!(self, For::Hole | For::OwnHole | For::BesideAHole)
        None
        None
        None
        self
        self.0 & of != 0
        self.code.ends_with("not-determined")
        self.faces.iter_mut().for_each(|it| f(&mut it.1));
        self.goal.iter_mut().for_each(&mut *f);
        self.is_marked("@cut")
        self.open.iter_mut().for_each(|it| f(&mut it.ty));
        self.parts.fields.is_empty() || self.is_marked("@unadvised")
        self.parts.fields.iter().any(|it| it.0 == mark)
        self.reads == Reads::Applied && self.by_hypotheses && !self.matches
        self.rests
        Some(&self.parts.fields.iter().find(|it| it.0 == "@gave-up")?.1)
        true
        true
        true
        written.sort_by_key(|it| tree[it.0].slot);
        }
        }
        }
        }
        }
        }
        }
        };
    /// [`Stands::follows`] as things stand now: what the task has asked for may have moved them.
    /// `_`, or an omitted implicit argument
    /// `cap`: a rule of the core's
    /// `first_of`: the core makes the calls of its list in turn, and reads the lists of those that it does not make
    /// `found`: a term for each blank of `entry`, then a `Type` for each level. The core solves them and runs the checks that waited; if
    /// `last`, one that still waits is refused. Returns what is known of them now, in the same form. `None`: a refusal, which the core
    /// `None`: a constant, as that of an `unfold … in` is from outside
    /// `None`: the shape states its type
    /// `𝕀`, `𝔽`, `[φ]` or a type; `None`: it is out of sight, and nothing in the task names it
    /// a call of a row, or in a term that has another in reserve
    /// a candidate for look-ups
    /// A constructor's bare name in its list is a name; else it is read as a term.
    /// a kernel item, as the call's author could write it
    /// a kernel item: table and id
    /// a limit of the run
    /// A listed term is one more hypothesis, of which it reads the type alone: the term may hold a hole.
    /// a note, and an addition to the refusal, if a rest is refused
    /// a number that is wider than that
    /// a recursive call that waits so
    /// A run that seeks advice may say more.
    /// a solution of what is open, for which the call may yet wait
    /// A step of the call was broken off, which over more that is computed may get further.
    /// a term or a text, of which so many bytes are shown
    /// a term that is built, of which a comparison waits so
    /// a term that is read if the task asks for it ([`Term::rests`], [`Around::check`])
    /// a term that states its type, read before the task is made
    /// a term that waits for a hole outside the entry too: it counts as a hole, and the blanks that its type names may stay open
    /// a term whose check waits for other blanks of the entry ([`Around::settle`])
    /// a value, under the entries and then under binders of the tactic's own, with their names and types
    /// advice is sought
    /// An argument for which it has not asked is not elaborated. Else its type is inferred, and it is put to the kernel.
    /// an omitted `⦃x⦄`
    /// an open level from outside, by its number among those of [`Task::levels`]; from the core, the number of the group's level blank
    /// another reading of the text around: the run of a recursion has turned to the blanks of its calls
    /// another refusal: its code, place and fields
    /// Another run of the task, before the answer's or for advice, took these steps beside those of the answer.
    /// applied to silently; empty if none is applied to anything.
    /// as any term that states its type: the omitted implicit arguments at its end become blanks
    /// as its module exports it
    /// At its last word it may go by what is known, where its goal is no data.
    /// call's own variables: these are numbered after those of [`Task::open`], through all [`Read`]s in the order of the arguments.
    /// closed: a function type over the `arity` variables of its context
    /// could be
    /// entries that a recursion has bound out of their order, each with the entry by which it is sorted
    /// Entries that the text cannot name though it binds them: the subject of an `elim` in its cases.
    /// for a plug-in's tactic of two terms: the core tries the first, and elaborates the second only if a call in the first finds nothing
    /// For an editor: the term for a bare name of the list, whose last so many arguments the text leaves out, and its type.
    /// gives as the call's.
    /// How little it helps, for the choice among the refusals of a `first_of`: the least is told, of equals the first. [`No::STANDS`]: no
    /// how many level parameters the declaration has, and how many levels in sight are open
    /// how many levels are left open
    /// how the core elaborates the entries of a list
    /// in a probe; `true`: in the run for its notes
    /// in a signature, a `data` or `record` declaration, a block's parameters or an `open` line
    /// in a type, also inside a body
    /// in it is open.
    /// in the body of an `abbrev`; of an `unfoldable` definition
    /// in the order of need; each type stands under those before it, `term` and `ty` under all
    /// in the text of a call that is tried
    /// in the value of a `let`, or in the body of a `where`-bound function
    /// it begins with `only`: no variable around the call is in reach
    /// it has values, checked by the kernel, at which the goal fails
    /// It is for what is not known yet, and so no refusal for good: the codes of all such end alike.
    /// It may look at variables that are not in reach, so it is handed all.
    /// It refuses an open goal in its own words, also where other declarations read the term and the core would refuse for it.
    /// It solves the blanks of an entry by matching. If not, the entry is taken as a function of its blanks, and refused if anything else
    /// it states its type; else it is checked against its goal
    /// It uses the hypotheses in reach, so a call waits until their types are known.
    /// its number in the core, for a refusal that names it
    /// Its text determines its term, as a rule of typing does, so it need not wait for its context where other declarations read the term.
    /// its whole name
    /// more of the tactic's own code, which has called another's, unless it says that there is none
    /// no answer, and why
    /// Not before the task: each is handed as a name, and is read as a [`Takes::Rest`] is.
    /// Nothing but the kernel reads its term, so the tactic need not check it.
    /// of [`Task::open`]: an `Argument`, an `Instance` or a `Hole` that the call's own text has made
    /// of a `let`, or of a variable that a match has defined; `None` also where the value is a hole
    /// of a shape that states its type
    /// of each argument that it still takes, as far as its head tells: whether `⦃ ⦄` binds it
    /// of the whole task, in the unit of the run's limit
    /// one for each argument of the call
    /// one for each argument, then the tactic's own set if the call has one
    /// one of a few forms, with its fields
    /// one of a few things, a label or a binder's name
    /// one under a λ that was read at a type with nothing open: no match seeks it
    /// parameters. The terms name them from [`NAMED_LEVELS`] on.
    /// stays open.
    /// the `where`-bound function that it is
    /// the bare name of a `where`-bound function: the function here, with no argument of its own; and the entry read as a term, if it
    /// The bare name of a definition, or of constructors, which is not elaborated. One head for each item that it names, with what that is
    /// the blank of [`Task::open`] that it names as not determined, or the open level
    /// the call once more, with the steps that it asks for
    /// The call's work has met its ceiling, so nothing is known of its goal.
    /// the context, outermost first
    /// The entries in reach, in their order (s4 §4.13).
    /// The first answer to a task stands, but for a term that was not checked; [`Limit::Body`] replaces any. A later refusal is taken if
    /// the first has no parts, or at its place, with its code or with neither having looked.
    /// the holes in sight, and the blanks for which the call does not wait, each after those that its type names
    /// the kernel's refusal of this term at this type, or as a type
    /// The levels that were left out at a name of the list and that nothing has told: the item, the name's place, and which of its
    /// the name of its kind, and its code
    /// the name of the set that brought it
    /// The number of the `first_of` whose call this is. Its calls share what they compute, until [`Tactics::row_ends`].
    /// the refusal that this term is not determined yet, and what it is called
    /// the run for the whole text, after the one up to an `open` line
    /// the same under binders of the entry's text, as a function of their variables; or a part of what a comparison has found
    /// the same, to be shown as it is written
    /// the symbols that hold here, in the order in which they were assumed
    /// The tactic has not checked it: on a refusal of the kernel's, the run for words makes the call with `unread` off.
    /// The tactic looked for a proof, within its bounds or up to one. If not, it could not use its list or goal.
    /// The task has looked through these definitions, so what is shown may name them.
    /// the task once more, with other values handed where they hold a hole
    /// The text, checked now and by itself against the one type given. `None`: a refusal, as of `settle`; so too if something in the term
    /// The texts to be checked where the call stands, each against its type; `None`: against the goal. A text that is not here is not read.
    /// the written variables in scope, by slot, each with its entry; `None`: it has none here
    /// those at its end stay: it is a function of them
    /// try goes past it.
    /// Under the entries and then one variable for each of `rests`. It may name a blank or level of an argument that is left open, at the
    /// Up to this rank the call could not use its list or its goal.
    /// what an editor shows at the tactic's name ([`Around::hovers`])
    /// what else is assumed: one equation or one variable each, with the number of entries under which it holds
    /// What fills an omitted `⦃x⦄` of the one type given. Nothing is solved. `None`: nothing fits; no root: it is refused, or not decided.
    /// what its writer has in mind, who has asked for fewer steps than the default; or nothing, since its term goes nowhere
    /// what stands after the mark `←`, and the entry with its mark
    /// what the call was deciding when a limit of the run stopped it
    /// what the declaration has defined and the kernel does not hold yet, each after those that it names
    /// what the declaration's limits leave: steps, bytes of values, the lowest address of the stack
    /// What was found names an entry that has no type: the task is to end, and is made again with that type. `spent`: its steps, which then count.
    /// What was read and does not stand in `term`: the text, its term and its type. Each goes to the kernel as a question.
    /// Whether a bare name of the list can be elaborated as a term. If not, the core keeps the refusal, as of `settle`.
    /// Whether a refusal is to come with advice that takes more tries.
    /// Whether an editor listens.
    /// whether it is below zero, and its size
    /// Whether the entry is a `let` that was handed with no value, since its term waits.
    /// Whether the entry is a `let` that was handed with no value, since that is, or holds, a hole or a term that waits.
    /// Whether the kernel takes the one term given for a proof of the goal. `None`: it cannot be asked, since something in the question is open.
    /// Whether the text of the group has a hole.
    /// Whether the types of all the entries in reach were handed. If not, a task that wants them ends at [`Limit::Body`], and is made again
    /// Whether they are kept back since something in them is open. To ask this is not to want them.
    /// with them.
    abbrev,
    Absent,
    Advice,
    Applied,
    args,
    Argument,
    arity,
    asks_for_its_goal,
    at,
    back,
    barred,
    Beneath,
    BesideAHole,
    blanks,
    body
    by,
    by_hypotheses,
    Cap,
    Check,
    chooses_nothing,
    Clipped(Box<Datum>, u32),
    Declined(String),
    Doing,
    entries,
    Entry(u32),
    faces,
    FirstOf,
    Flag(bool),
    fn advice_took(&mut self, _steps: u64) {}
    fn advises(&self) -> bool {
    fn bars_the_hypotheses(&self) -> bool {
    fn begins_anew(&self, _spent: u64) -> bool {
    fn check(&mut self, _text: TmId, _ty: &Terms) -> Option<Terms> {
    fn follows(&self) -> Follows {
    fn hands_the_hypotheses(&self) -> bool {
    fn has_a_hole(&self) -> bool {
    fn has_a_value_to_come(&self, _entry: u32) -> bool {
    fn holds(&mut self, _proof: &Terms) -> Option<bool> {
    fn hovers(&self) -> bool {
    fn is_a_term(&mut self, _name: TmId) -> bool {
    fn is_marked(&self, mark: &str) -> bool {
    fn look_up(&mut self, ty: &Terms) -> Option<Terms>;
    fn row(&self) -> Option<u32> {
    fn row_ends(&self, _row: u32) {}
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer;
    fn settle(&mut self, entry: TmId, found: &Terms, last: bool) -> Option<Terms>;
    fn tactic(&self, of: Item) -> Option<&Tactic>;
    fn unfolded(&mut self, _bodies: &mut dyn Iterator<Item = u32>) {}
    fn was_read_as(&mut self, _name: TmId, _left_out: u32, _both: &Terms) {}
    fn withholds(&self, _entry: u32) -> bool {
    follows,
    Form(String, Vec<(String, Datum)>),
    form,
    goal,
    Guard,
    Hole,
    Hover,
    id,
    in_a_try,
    in_a_type,
    in_brackets
    Inner,
    instance
    Instance,
    is
    Item(Item),
    Kernel(Box<Datum>, Option<Root>),
    Later,
    leaves_unread,
    Level(u32),
    levels,
    levels,
    Limit(Limit),
    List(Vec<Datum>),
    List(Vec<Listed>),
    List,
    locals,
    matches,
    Name(Vec<Head>),
    name,
    name,
    name,
    named,
    No(No),
    No(String, Place, Vec<(String, Datum)>),
    nodes,
    Note,
    number
    Number(bool, u64),
    of,
    OfTheRest,
    OnDemand,
    only,
    Open(Box<Datum>, String),
    open,
    OrElse,
    OwnArgument,
    OwnHole,
    OwnInstance,
    passes_over,
    Place(Place),
    placed,
    probe
    pub abbrev: bool,
    pub args: Vec<Arg>,
    pub args: Vec<Root>,
    pub arity: u32,
    pub asks_for_its_goal: bool,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub back: bool,
    pub barred: Vec<u32>,
    pub blanks: Vec<Blank>,
    pub body: Option<Root>,
    pub by: Option<TmId>,
    pub by_hypotheses: bool,
    pub chooses_nothing: bool,
    pub code: String,
    pub code: String,
    pub const A_READING: u8 = 4;
    pub const A_SOLUTION: u8 = 2;
    pub const A_WORD: u8 = 1;
    pub const AN_ASK: u8 = 16;
    pub const AT_FAULT: u8 = 1;
    pub const MORE_STEPS: u8 = 8;
    pub const STANDS: u8 = u8::MAX;
    pub const THE_HOST: u8 = 64;
    pub const THE_WHOLE: u8 = 32;
    pub dropped: Vec<(TmId, Root, Root)>,
    pub entries: Vec<Entry>,
    pub faces: Vec<(u32, Root)>,
    pub fields: Vec<(String, Datum)>,
    pub fn any(self, of: u8) -> bool {
    pub fn broke_off(&self) -> bool {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
    pub fn gave_up(&self) -> Option<&Datum> {
    pub fn goes_by_types(&self) -> bool {
    pub fn in_reach(&self, tree: &Tree) -> Vec<u32> {
    pub fn is_a_hole(self) -> bool {
    pub fn is_for_now(&self) -> bool {
    pub fn kind(&self) -> Kind {
    pub fn met_a_bound(&self) -> bool {
    pub fn wants_advice(&self) -> bool {
    pub fn with_the_words_of(mut self, again: Answer) -> Answer {
    pub follows: Follows,
    pub form: Form,
    pub goal: Option<Root>,
    pub goal_fails: bool,
    pub id: u32,
    pub in_a_try: bool,
    pub in_a_type: bool,
    pub in_brackets: Vec<bool>,
    pub instance: bool,
    pub is: Is,
    pub is: Remark,
    pub item: Item,
    pub kind: String,
    pub leaves_unread: bool,
    pub levels: (u32, u32),
    pub levels: u32,
    pub levels: Vec<(Item, Place, u32)>,
    pub levels: Vec<Root>,
    pub locals: Vec<Local>,
    pub looked: bool,
    pub matches: bool,
    pub name: String,
    pub name: String,
    pub name: String,
    pub named: bool,
    pub nodes: Vec<u8>,
    pub nodes: Vec<u8>,
    pub nodes: Vec<u8>,
    pub nodes: Vec<u8>,
    pub notes: Vec<Note>,
    pub number: u32,
    pub of: Option<DeclId>,
    pub only: bool,
    pub open: Option<(bool, u32)>,
    pub open: Vec<Open>,
    pub parts: Parts,
    pub parts: Parts,
    pub passes_over: bool,
    pub placed: Vec<(u32, u32)>,
    pub probe: Option<bool>,
    pub reads: Reads,
    pub rests: Vec<(TmId, Option<Root>)>,
    pub room: (u64, u64, usize),
    pub roots: Vec<Option<Root>>,
    pub said: Said,
    pub says_little: u8,
    pub seeks: bool,
    pub sees_all: bool,
    pub shapes: Vec<Shape>,
    pub signature: bool,
    pub stands: For,
    pub stands: For,
    pub stands: Stands,
    pub states: bool,
    pub steps: u64,
    pub symbols: Vec<u32>,
    pub takes: Vec<Takes>,
    pub takes_constructors: bool,
    pub term: Root,
    pub term: Root,
    pub text: TmId,
    pub tried: bool,
    pub ty: Option<Root>,
    pub ty: Option<Root>,
    pub ty: Root,
    pub ty: Root,
    pub ty: Root,
    pub ty: Root,
    pub unchecked: bool,
    pub unfoldable: bool,
    pub unread: bool,
    pub value: Option<Root>,
    pub whole: TmId,
    pub written: Vec<(Var, Option<u32>)>,
    reads,
    Recursion,
    Ref(u8, u32),
    Rest,
    Rest,
    room
    Row(Vec<(String, Datum)>),
    seeks,
    sees_all
    shapes,
    signature,
    stands,
    stands,
    states
    Subject(Read),
    Subject,
    symbols,
    takes,
    takes_constructors,
    Task,
    Term(Read),
    Term(Root, Vec<(String, Root)>),
    Term(Term),
    term,
    Text(TmId),
    text,
    tried,
    ty,
    ty,
    ty,
    ty,
    unfoldable,
    unread,
    value,
    Where(Read, Option<Read>),
    whole,
    Wide(i128),
    Word(String),
    Writable(u8, u32),
    Written(Root, Vec<(String, Root)>),
    written,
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
    }
    }
    }
    }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq, Default)]
#[derive(Clone, Debug, PartialEq, Default)]
#[derive(Clone, Debug, PartialEq, Default)]
#[derive(Clone, Debug, PartialEq, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A tactic's call as a closed task (s4 §4.13): terms go in, a term comes back. The core elaborates the text of a call; a tactic looks at
//! Every term of a task stands under ALL its `n` entries (so one value is written once), and under the binders that its field names.
//! its forms at most.
//! Level parameters: the declaration's, then the open ones from outside the call, then an entry's own. A blank from outside is a node of
//! tag 51, which the wire to the kernel does not have, with its number in [`Task::open`]; it is applied to what stands for its variables.
//! TERMS are the wire's nodes (docs/kernel/wire.md) with lists of names and levels of their own, and a [`Root`] is a node's number.
///
/// [`Task::open`]; `@wanting`, the axioms whose bodies it has asked for; and three marks: `@unadvised`, another run would add advice;
/// `@cut`, a step was broken off at a bound; `@untold`, writing the parts out met a limit. And `@gave-up`, if the call stopped at a bound;
/// `@here`, a term of its context; `@goal`; `@read`, whether it stands in a signature, and in a body that unfolds; `@making`, its number
/// `@named`, the definitions in what it was handed, and `@met`, those that it came to.
/// A closed definition. A term names it as `Def id` at the declaration's own levels.
/// A remark of the tactic's, which changes no verdict.
/// A term over what its reading has left open.
/// An entry of a list; a set's members stand in its place.
/// An item with what its name is given here: the levels (each as a `Type`) and parameters of the blocks that it shares, or what its `use`
/// From the core, which also turns each root into a `Shown` and each entry into a term: `@call`, the call's node;
/// How a tactic's calls are read: the part of its row that the core goes by.
/// in `Made::calls`; `@beside`, the `@gave-up` of another call of its row. (A tactic may add a line by that name too.)
/// In parts, the level parameters from this one on are those that the field `@levels` lists: left out at a name that a tactic has read.
/// Its terms name earlier entries alone.
/// line passes. Of a constructor: those of its data type.
/// Names that begin with `@` are no fields of a page. From the tactic: `@blanks`, the task's own blanks that the terms show, numbered after
/// Terms that go to and fro while a task runs, each under the task's entries.
/// The host's tactics. It records what a task reads.
/// What a refusal or a note shows, by the names of the fields on its code's page.
/// What a running task asks of the core where the call stands.
/// What may follow if the call is refused: a set of these. If it is empty, the refusal stands.
/// Where the call stands, as far as a tactic may go by it.
bytes_enum!(Arg { 0 List(a), 1 Subject(a), 2 Rest });
bytes_enum!(For { 0 Argument, 1 Inner, 2 Instance, 3 Check, 4 Recursion, 5 Hole, 6 Guard, 7 OwnArgument, 8 OwnHole, 9 OwnInstance, 10 Beneath, 11 BesideAHole });
bytes_enum!(Form { 0 Task, 1 Cap, 2 FirstOf, 3 OrElse });
bytes_enum!(Is { 0 Name(a), 1 Where(a, b), 2 Term(a) });
bytes_enum!(Reads { 0 Applied, 1 OfTheRest, 2 OnDemand });
bytes_enum!(Takes { 0 List, 1 Subject, 2 Rest });
bytes_struct!(Blank { ty, at, stands });
bytes_struct!(Entry {
bytes_struct!(Follows(set));
bytes_struct!(Head { item, levels, args });
bytes_struct!(Listed {
bytes_struct!(Local {
bytes_struct!(Open {
bytes_struct!(Read {
bytes_struct!(Shape {
bytes_struct!(Stands {
bytes_struct!(Tactic {
bytes_struct!(Task {
impl Answer {
impl Follows {
impl For {
impl No {
impl Tactic {
impl Task {
impl Term {
pub const NAMED_LEVELS: u32 = 60_000;
pub enum Arg {
pub enum Datum {
pub enum For {
pub enum Form {
pub enum Is {
pub enum Reads {
pub enum Remark {
pub enum Said {
pub enum Takes {
pub struct Answer {
pub struct Blank {
pub struct Entry {
pub struct Follows(pub u8);
pub struct Head {
pub struct Listed {
pub struct Local {
pub struct No {
pub struct Note {
pub struct Open {
pub struct Parts {
pub struct Read {
pub struct Shape {
pub struct Stands {
pub struct Tactic {
pub struct Task {
pub struct Term {
pub struct Terms {
pub trait Around {
pub trait Tactics {
pub type Root = u32;
use crate::bytes::{bytes_enum, bytes_struct};
use crate::finding::{Kind, Limit};
use crate::syntax::{CallId, DeclId, Item, Origin, Place, TmId, Tree, Var};
use std::collections::HashSet;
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
});
});
});
});
});
});
});
});
});
