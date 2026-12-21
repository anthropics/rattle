// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Display names for a context kept live, binder by binder: [`LiveScope`], over the kernel
//! printer's table of taken names ([`Names`]). Its one user is `elab::LiveNames`.

use crate::hash::Map;
use antt_terms::syntax::TmId;
use antt_text::copy::Copier;
use antt_text::print::Names;
use std::sync::Arc;

/// Display names for a context kept LIVE, binder by binder, so that printing a term under a
/// deep context costs the term, not the context (hover information is one print per syntax node:
/// settling the whole context per print made it quadratic in the nesting). A print of a term that mentions a binder that is not
/// shown does cost the context: every level outside the innermost such binder ([`LiveScope::name_late`]). The names are a
/// function of the binders' current facts, not of the order they arrived in — the rule
/// [`antt_text::print::Printer::scope`] applies to a whole scope at once, with one addition:
///
/// * the binders the reader can WRITE take their hints first, innermost first: each exactly as
///   written, unless the name is kept from it (a global's; a level parameter's is not, since levels are read apart), then suffixed
///   like the rest — where who can be written by what follows the surface scope: every name a
///   binder was written by claims its spelling, the newest claim wins ([`LiveBinder::age`],
///   [`LiveBinder::shadows`]), and a binder is writable by the newest of its names that won;
/// * the other shown binders follow outermost first: first those whose hint is free, so that no suffix takes another binder's name, then the rest,
///   each hint made fresh against everything decided before it (`x'`, `x''`, `x3`, … one past the highest suffix in use);
/// * (the addition) no binder is displayed by the exact name of a global — it takes the next
///   suffix — and a shown binder NAMED like a global keeps that name reserved from the others;
/// * (a second addition) nor by a name that an item of the module being checked has inside it, or that a `use` line of its header or an
///   `open` line brought, except for a binder that the source itself writes with that name ([`LiveScope::own`]);
/// * (a third) no name that the display makes is one that the declaration's text binds or uses as a label ([`LiveScope::bound`]);
/// * (a fourth) a binder whose hint is not written, and is claimed for something else, takes a suffix ([`LiveBinder::gives_way`]);
/// * a binder not shown (hidden, or neither written nor proper) takes no name — a reference to
///   it would print `‹hidden›` — until a printed term mentions it: then it is named, after
///   everything else, for that print only, and with it every binder not shown that lies outside it,
///   from the context's outermost on, so that its name does not hang on which of them the term mentions;
/// * the fixed names a printed term mentions (definitions, sorts, fields) are kept from every
///   binder for that print.
///
/// Kept live by re-deciding, on each change, only the binders it can AFFECT. A binder's name
/// depends on two things: whether its hint is taken, and which taken names read as its hint plus
/// a suffix. So a change to the binders hinted `h` touches: their namesakes; `h`'s live
/// prefixes (`x'3` counts toward `x'`); the live spellings that the names they hold, or could
/// take next, ARE or have as a prefix (`x` shadowed thirteen deep takes `x13`, suffix 3 of a
/// live `x1`); and, when some of them take suffixed names, every live spelling extending `h`
/// (their names count toward `h`'s suffixes and are decided in order with them) — followed to a
/// closure, cleared, and re-decided together in the rule's order — and again, to a fixpoint, for
/// anything a name that moved newly reads into. A push or pop re-decides of its own namesakes
/// only those from the name's writable owner inward while a writable binder owns the plain name
/// across the step (the rule decides that one first and the rest outermost first past it), and
/// only the binder itself when it is not written (the rule decides it after all its
/// namesakes). Cost
/// per step: one binder for distinct names, and still one or two for a name repeated while a
/// writable binder owns its plain spelling (a nest of shadowing `x`) or the arrivals are not
/// written (`λ _` under `(x : A) → …`); the whole family when a WRITTEN binder arrives or
/// leaves and the plain name is kept from it (a global's), its claimant
/// is hidden, or other spellings join the closure.
/// Every change is undoable to a [`LiveScope::checkpoint`]; popping a binder undoes what was
/// re-decided since it was pushed; a scope built in one batch ([`LiveScope::begin_batch`]) is
/// settled once and its later pops are not logged. The randomized tests at the end of this file
/// hold it to [`antt_text::print::Printer::scope`] on the same facts.
pub struct LiveScope<'g> {
    taken: Names,
    floor: usize,
    /// whether a name is a global's (a binder never displays one: it takes the next suffix)
    global: Box<dyn Fn(&str) -> bool + 'g>,
    /// whether a name is how an item of the module being checked is written inside it, or is one that a `use` line of its header brings,
    /// or one that an `open` line brought and that is in force, or a part of the name of an operator in scope, or a word that would be read as a section of one that is an item: an own name. Such a name is kept from
    /// every binder but the one that is WRITABLE by it: that binder really hides the item in the source, keeps its
    /// written name, and the item is told apart instead (an opened field is then written as a projection)
    own: Box<dyn Fn(&str) -> bool + 'g>,
    /// whether the declaration's text binds a name somewhere, or writes it as a pattern's label. The binder may be in the context under another name, as one of the signature's that the clause renames.
    bound: Box<dyn Fn(&str) -> bool + 'g>,
    /// by name, the runs `[from, to)` of suffixes under which it was found bound ([`LiveScope::past_the_bound`])
    bound_runs: std::cell::RefCell<Map<Arc<str>, std::collections::BTreeMap<u64, u64>>>,
    /// the names that the text binds here with no level ([`LiveScope::hold`]), each once, oldest first
    held: Vec<Arc<str>>,
    /// the levels that lost their written names to one of them
    lost: Vec<usize>,
    slots: Vec<LiveSlot>,
    /// the levels hinted by each exact name, ascending
    by_hint: Map<Arc<str>, Vec<usize>>,
    /// the live CLAIMS of each exact name (a written binder's own name, and each name a binder
    /// shadows), ordered so that the set's LAST element is the newest claim and, among claims of
    /// one age, the outermost binder's, its own name before one it shadows: what
    /// [`LiveScope::newest_claimant`] reads
    claims: Map<Arc<str>, std::collections::BTreeSet<Claim>>,
    /// (level, its slot before) for every change of a level's facts, oldest first
    slot_log: Vec<(usize, LiveSlot)>,
    /// while a whole lineage is replayed at once ([`LiveScope::begin_batch`]): the hints
    /// touched, recomputed ONCE at the end rather than per step
    batch: Option<Vec<Arc<str>>>,
    /// the hints more than one binder carries (where shadowing can matter)
    contested: Map<Arc<str>, ()>,
    /// for each name `p` that a live hint may read as with a suffix taken off ([`Self::prefixes`]): those
    /// hints (`x` ↦ `x1`, `x13`, `x'`, `x'3`, `x30`, …) — the spellings that read as `p` plus a
    /// suffix, so that their names move `p`'s suffix count
    extensions: Map<Arc<str>, Vec<Arc<str>>>,
    /// after [`LiveScope::end_batch`]: names are no longer logged for undo (a scope built in one
    /// batch is never restored; pops re-decide what they affect)
    settled: bool,
    /// the next surface-slot sequence number ([`LiveBinder::age`])
    next_age: u64,
    /// per level: whether the last recompute made it the WRITABLE holder of its hint
    writable: Vec<bool>,
    /// per level: the global's name it is displayed by and holds reserved on its account, if any
    /// (a shown binder named like a global keeps that name, and so its suffixed readings, from
    /// every other binder: the rule's reserved names)
    reserved: Vec<Option<Arc<str>>>,
    /// `antt_text::copy::Variables::is_found_again`
    pub found_again: Arc<[antt_text::copy::Found]>,
    /// `antt_text::copy::Variables::faces_bear_on_instances`
    pub faces_bear: bool,
    /// `antt_text::copy::Variables::stands_under_a_face`
    pub under_a_face: Vec<TmId>,
}

/// What a print is told of the context's variables beside their names (`Copier::term_under`'s `hidden` and `written`): what else
/// hides a name, a held one for instance; whether a name is the one that the reader writes a variable by ([`LiveScope::written_by`]); and which declared
/// record a variable is of ([`LiveBinder::record`]).
pub type Beside<'a> = (&'a [Arc<str>], antt_text::copy::Written<'a>);

/// What a [`LiveScope`] tells a print of its binders (`antt_text::copy::Variables`), of the fields that it reads: a print holds `taken`
/// meanwhile.
struct Known<'a> {
    slots: &'a [LiveSlot],
    writable: &'a [bool],
    /// by level: what is printed is part of a record that has a line for the binder, with its name and its type
    /// ([`LiveScope::print_prefixes`]). Empty where there is no such record
    listed: &'a [bool],
    found_again: &'a [antt_text::copy::Found],
    faces_bear: bool,
    under_a_face: &'a [TmId],
}

/// What is hidden in a text that stands over the first binders of a context and is read under all of them (`Copier::term_under`'s `hidden`). A later binder whose name
/// says which variable it is ([`Known`]'s `written`) hides whatever else the printer would write by that name: an item, the data type that a constructor may
/// come to stand behind, the word `Path`. One list serves texts of every depth.
struct Later {
    /// the levels of such binders, outermost first, leaving out any whose name the end of `hidden` holds already
    levels: Vec<usize>,
    /// their names, in that order; then [`LiveScope::prefix_table`]'s second result, which counts at every depth
    hidden: Vec<Arc<str>>,
}

impl Later {
    /// For a text over the first `depth` binders.
    fn than(&self, depth: usize) -> &[Arc<str>] {
        &self.hidden[self.levels.partition_point(|&l| l < depth)..]
    }
}

impl antt_text::copy::Variables for Known<'_> {
    fn written(&self, lvl: usize, name: &str) -> bool {
        // (a print names a binder by the one name that the scope has settled for it, which is the name that its line shows)
        self.listed.get(lvl) == Some(&true)
            || LiveScope::written_by_in(self.slots, self.writable, lvl, name)
    }

    fn record(&self, lvl: usize) -> Option<antt_text::copy::TypeHead> {
        self.slots.get(lvl)?.b.record
    }

    fn cannot_be_written(&self, lvl: usize) -> bool {
        self.writable.get(lvl) != Some(&true) || self.slots[lvl].b.applied_only
    }

    fn is_an_instance(&self, lvl: usize) -> bool {
        (self.slots.get(lvl)).is_some_and(|slot| slot.b.instance == Some(true))
    }

    fn is_found_again(&self, it: &antt_text::copy::Found) -> bool {
        self.found_again.contains(it)
    }

    fn faces_bear_on_instances(&self) -> bool {
        self.faces_bear
    }

    fn stands_under_a_face(&self, t: TmId) -> bool {
        self.under_a_face.contains(&t)
    }

    fn telescope(&self, lvl: usize) -> Option<Arc<[antt_text::copy::Position]>> {
        self.slots.get(lvl)?.b.telescope.clone()
    }

    fn let_of(&self, part: &antt_text::copy::PartOf) -> Option<usize> {
        (self.slots.iter()).rposition(|slot| slot.b.part_of.as_deref() == Some(part))
    }
}

/// One claim of a spelling ([`LiveScope::claims`]): its age (the surface slot's sequence number);
/// the claiming binder's level, reversed so that of two claims of one age the OUTER binder's
/// sorts later; and whether the spelling is the binder's own current name (else one it shadows).
type Claim = (u64, std::cmp::Reverse<usize>, bool);

#[derive(Clone)]
struct LiveSlot {
    b: LiveBinder,
    /// `slot_log.len()` when this level was pushed: popping it undoes later changes
    log: usize,
}

/// What a [`LiveScope`] needs to know of one binder. It is SHOWN — takes a name now rather
/// than only when a printed term mentions it — when not hidden and either writable or proper.
#[derive(Clone, Debug)]
pub struct LiveBinder {
    /// its display hint (the written name if writable, else a written or declared name)
    pub hint: Arc<str>,
    /// `hint` is the binder's own written name (the reader can write it by that name unless an
    /// inner binder is written the same, or the surface numbering in force leaves it out)
    pub written: bool,
    /// it has a name of its own worth listing even when not writable (a declared name that is
    /// not `_`, and not a definition only the compiler can name)
    pub proper: bool,
    /// left out of display (a match has superseded it)
    pub hidden: bool,
    /// the name that it was declared by would mean something else when pasted, as a rule a signature's argument; counts only where `hint` is not written
    pub gives_way: bool,
    /// The reader writes it by `hint`, but only applied: it is a function being defined, in a reading of its clause in which the function is a variable, and a function
    /// names itself only in a call. It holds its name as any written binder does. Where a variable would stand alone, as among a metavariable's arguments, it counts as
    /// one that cannot be written ([`LiveScope::writable`]).
    pub applied_only: bool,
    /// of such a function: the positions of its signature, if one of them is implicit (`antt_text::copy::Variables::telescope`); no name hangs on it
    pub telescope: Option<Arc<[antt_text::copy::Position]>>,
    /// when its written name was given (a surface slot's sequence number, assigned by the scope:
    /// later slots claim a spelling before earlier ones, whatever levels they name); 0 unwritten
    pub age: u64,
    /// other names the binder was WRITTEN by before its current one, with their ages (a
    /// component a sibling clause's pattern named, re-named by this clause's alias): not
    /// displayed, but each still claims its spelling against earlier slots, as every surface slot
    /// does
    pub shadows: Vec<(Arc<str>, u64)>,
    /// the declared record or the definition at the head of its type, if the context's entry itself shows that, or the solution of the metavariable that the entry is; in a
    /// scope that was built for a goal's record also a whole type ([`LiveScope::tell_the_record`]) (`antt_text::copy::Variables::record`); no name hangs on it
    pub record: Option<antt_text::copy::TypeHead>,
    /// its type was a metavariable when the binder was made: `record` may be told once that is solved; no name hangs on it
    pub waits: bool,
    pub kind: crate::elab::LevelKind,
    /// of an instance variable: `antt_text::copy::Variables::is_an_instance`
    pub instance: Option<bool>,
    /// it is a `let` that is defined as this part of an earlier variable (`antt_text::copy::Variables::let_of`)
    pub part_of: Option<Arc<antt_text::copy::PartOf>>,
}

/// A point of a [`LiveScope`] to return to ([`LiveScope::restore`]).
#[derive(Clone, Copy, Debug)]
pub struct LiveMark {
    depth: usize,
    taken: usize,
    slots: usize,
    held: usize,
    lost: usize,
}

impl<'g> LiveScope<'g> {
    /// An empty context under a definition with these level parameter names; `global` says
    /// whether a name is a global's (no binder displays one).
    pub fn new(
        level_names: &[Arc<str>],
        global: Box<dyn Fn(&str) -> bool + 'g>,
        own: Box<dyn Fn(&str) -> bool + 'g>,
    ) -> LiveScope<'g> {
        let taken = Names::of_levels(level_names);
        LiveScope {
            floor: taken.len(),
            taken,
            global,
            own,
            bound: Box::new(|_| false),
            bound_runs: Default::default(),
            held: Vec::new(),
            lost: Vec::new(),
            slots: Vec::new(),
            by_hint: Map::default(),
            claims: Map::default(),
            slot_log: Vec::new(),
            batch: None,
            contested: Map::default(),
            extensions: Map::default(),
            settled: false,
            next_age: 1,
            writable: Vec::new(),
            reserved: Vec::new(),
            found_again: [].into(),
            faces_bear: false,
            under_a_face: Vec::new(),
        }
    }

    /// With [`Self::bound`].
    pub fn in_a_text_that_binds(self, bound: Box<dyn Fn(&str) -> bool + 'g>) -> LiveScope<'g> {
        LiveScope { bound, ..self }
    }

    /// How many binders it names.
    pub fn depth(&self) -> usize {
        self.slots.len()
    }

    /// The display name of the binder at level `lvl` (`‹hidden›` if it has none).
    pub fn name(&self, lvl: usize) -> &str {
        &self.taken[self.floor + lvl]
    }

    /// Whether the binder at `lvl` currently has a name (writable here, or proper; not hidden).
    pub fn shown(&self, lvl: usize) -> bool {
        let b = &self.slots[lvl].b;
        !b.hidden && (self.owns_its_name(lvl) || b.proper)
    }

    /// [`LiveBinder::record`] of the binder at `lvl`.
    pub fn record(&self, lvl: usize) -> Option<antt_text::copy::TypeHead> {
        self.slots[lvl].b.record
    }

    /// Sets [`LiveBinder::record`] of the binder at `lvl`, of whose type at most the head was known, for the prints that this scope makes from now on. No name hangs on it. For a
    /// scope that was built for one goal's record, which holds more of a binder's type than its facts do.
    pub fn tell_the_record(&mut self, lvl: usize, record: antt_text::copy::TypeHead) {
        use antt_text::copy::TypeHead;
        assert!(
            !matches!(self.slots[lvl].b.record, Some(TypeHead::Whole(..))),
            "a whole type is told again"
        );
        self.slots[lvl].b.record = Some(record);
    }

    /// Swaps [`LiveBinder::record`] of each binder that `records` lists, by its level, with what it lists.
    pub fn swap_records(&mut self, records: &mut [(usize, Option<antt_text::copy::TypeHead>)]) {
        for (lvl, record) in records {
            std::mem::swap(&mut self.slots[*lvl].b.record, record);
        }
    }

    /// The binder's current facts.
    pub fn facts(&self, lvl: usize) -> LiveBinder {
        self.slots[lvl].b.clone()
    }

    /// Whether the binder at `lvl` is the one the reader writes by its name here, and can write alone ([`LiveBinder::applied_only`]).
    pub fn writable(&self, lvl: usize) -> bool {
        self.owns_its_name(lvl) && !self.slots[lvl].b.applied_only
    }

    /// Whether the binder at `lvl` is the one the reader writes by its name here.
    fn owns_its_name(&self, lvl: usize) -> bool {
        self.writable.get(lvl).copied().unwrap_or(false)
    }

    /// [`LiveBinder::instance`] of the binder at `lvl`.
    pub fn instance(&self, lvl: usize) -> Option<bool> {
        self.slots[lvl].b.instance
    }

    /// [`LiveBinder::part_of`] of the binder at `lvl`.
    pub fn part_of(&self, lvl: usize) -> Option<&antt_text::copy::PartOf> {
        self.slots[lvl].b.part_of.as_deref()
    }

    /// [`LiveBinder::kind`] of the binder at `lvl`.
    pub fn kind_of(&self, lvl: usize) -> crate::elab::LevelKind {
        self.slots[lvl].b.kind
    }

    /// [`LiveBinder::telescope`] of the binder at `lvl`.
    pub fn telescope_of(&self, lvl: usize) -> Option<Arc<[antt_text::copy::Position]>> {
        self.slots[lvl].b.telescope.clone()
    }

    /// Whether `name` is the very name that the reader writes the binder at `lvl` by (`antt_text::copy::Written`): the binder is
    /// [`Self::writable`], and `name` is a name that it was written by. A writable binder whose written name is kept from it (a
    /// global's, the library's) is displayed with a suffix, which is the display's own.
    pub fn written_by(&self, lvl: usize, name: &str) -> bool {
        Self::written_by_in(&self.slots, &self.writable, lvl, name)
    }

    /// [`Self::written_by`], of the fields that it reads: a print holds `taken` meanwhile.
    fn written_by_in(slots: &[LiveSlot], writable: &[bool], lvl: usize, name: &str) -> bool {
        writable.get(lvl) == Some(&true)
            && (*slots[lvl].b.hint == *name
                || (slots[lvl].b.shadows.iter()).any(|(written, _)| **written == *name))
    }

    /// The text binds `name` here with no level. Earlier binders can no longer be written by it, and prints treat it as taken ([`Beside`]). Undone by
    /// [`Self::restore`] alone: do not pop below the depth at which it was held. For a telescope's binders, none of which has a second name ([`LiveBinder::shadows`]).
    pub fn hold(&mut self, name: Arc<str>) {
        let claims = self.claims.get(&Self::key(&name)).into_iter().flatten();
        let written: Vec<usize> = claims.map(|claim| claim.1.0).collect();
        if !self.held.contains(&name) {
            self.held.push(name.clone());
            self.touch(std::slice::from_ref(&name));
        }
        for l in written {
            let mut b = self.facts(l);
            if b.written && b.hint == name {
                b.written = false;
                self.assign(l, &b);
                self.lost.push(l);
            }
        }
    }

    /// Whether [`Self::hold`] took its written name from the binder at `lvl`.
    pub fn lost_its_name(&self, lvl: usize) -> bool {
        self.lost.contains(&lvl)
    }

    /// The binders that have `name` as a hint which is not written, and do not give way.
    pub fn would_take(&self, name: &Arc<str>) -> Vec<usize> {
        let hinted = self.by_hint.get(&Self::key(name)).into_iter().flatten();
        let would = |l: &usize| {
            let b = &self.slots[*l].b;
            b.hint == *name && !(b.written || b.gives_way)
        };
        hinted.copied().filter(would).collect()
    }

    fn gives_way(&self, lvl: usize) -> bool {
        let b = &self.slots[lvl].b;
        b.gives_way && !b.written
    }

    fn own_or_held(&self, name: &str) -> bool {
        (self.own)(name) || self.held.iter().any(|it| **it == *name)
    }

    fn placeholder() -> Arc<str> {
        Arc::from("‹hidden›")
    }

    fn key(hint: &Arc<str>) -> Arc<str> {
        Names::base_of(hint.clone())
    }

    /// A binder that can never take a name (not written, not proper: an anonymous `_`) stays
    /// out of the indexes — it is named only when a print mentions it, after everything.
    fn indexed(b: &LiveBinder) -> bool {
        b.written || b.proper || !b.shadows.is_empty()
    }

    /// The spellings a binder is indexed under: its hint's key, and the names it shadows.
    fn keys(b: &LiveBinder) -> Vec<Arc<str>> {
        let mut ks = vec![Self::key(&b.hint)];
        for (s, _) in &b.shadows {
            let k = Self::key(s);
            if !ks.contains(&k) {
                ks.push(k);
            }
        }
        ks
    }

    /// The names that `key` may read as with a suffix taken off: what is left by stripping a trailing run of digits and primes, one
    /// character at a time (`x'3` ↦ `x'`, `x`). It hands out more than [`Names::readings`] reads (`x10` ↦ `x1`), which costs a re-decision and no more.
    fn prefixes(key: &str, f: &mut dyn FnMut(&str)) {
        let mut p = key;
        while let Some(q) = p.strip_suffix(|c: char| c == '\'' || c.is_ascii_digit()) {
            if q.is_empty() {
                break;
            }
            f(q);
            p = q;
        }
    }

    /// The claims binder `lvl` makes as its facts stand: its own name if written, and every name
    /// it shadows.
    fn claims_of(&self, lvl: usize) -> Vec<(Arc<str>, Claim)> {
        let b = &self.slots[lvl].b;
        let mut out = Vec::with_capacity(b.written as usize + b.shadows.len());
        if b.written {
            out.push((Self::key(&b.hint), (b.age, std::cmp::Reverse(lvl), true)));
        }
        for (s, a) in &b.shadows {
            out.push((Self::key(s), (*a, std::cmp::Reverse(lvl), false)));
        }
        out
    }

    fn enter(&mut self, lvl: usize) {
        if !Self::indexed(&self.slots[lvl].b) {
            return;
        }
        for (key, claim) in self.claims_of(lvl) {
            self.claims.entry(key).or_default().insert(claim);
        }
        for key in Self::keys(&self.slots[lvl].b) {
            let v = self.by_hint.entry(key.clone()).or_default();
            let at = v.partition_point(|&x| x < lvl);
            v.insert(at, lvl);
            match v.len() {
                1 => {
                    let exts = &mut self.extensions;
                    Self::prefixes(&key.clone(), &mut |p| {
                        exts.entry(Arc::from(p)).or_default().push(key.clone());
                    });
                }
                2 => {
                    self.contested.insert(key, ());
                }
                _ => {}
            }
        }
    }

    fn leave(&mut self, lvl: usize) {
        if !Self::indexed(&self.slots[lvl].b) {
            return;
        }
        for (key, claim) in self.claims_of(lvl) {
            if let Some(set) = self.claims.get_mut(&key) {
                set.remove(&claim);
                if set.is_empty() {
                    self.claims.remove(&key);
                }
            }
        }
        for key in Self::keys(&self.slots[lvl].b) {
            self.leave_key(lvl, key);
        }
    }

    fn leave_key(&mut self, lvl: usize, key: Arc<str>) {
        if let Some(v) = self.by_hint.get_mut(&key) {
            if v.last() == Some(&lvl) {
                v.pop();
            } else if let Ok(i) = v.binary_search(&lvl) {
                v.remove(i);
            }
            match v.len() {
                1 => {
                    self.contested.remove(&key);
                }
                0 => {
                    let exts = &mut self.extensions;
                    Self::prefixes(&key.clone(), &mut |p| {
                        if let Some(e) = exts.get_mut(p)
                            && let Some(i) = e.iter().position(|k| *k == key)
                        {
                            e.swap_remove(i);
                        }
                    });
                }
                _ => {}
            }
        }
    }

    pub fn checkpoint(&self) -> LiveMark {
        LiveMark {
            depth: self.slots.len(),
            taken: self.taken.mark(),
            slots: self.slot_log.len(),
            held: self.held.len(),
            lost: self.lost.len(),
        }
    }

    /// Undo everything since `m` (taken while the scope was no deeper than it has been since):
    /// binders pushed, facts changed, names recomputed.
    pub fn restore(&mut self, m: LiveMark) {
        self.held.truncate(m.held);
        self.lost.truncate(m.lost);
        self.truncate(m.depth);
        self.taken.rollback(m.taken);
        self.restore_slots(m.slots);
    }

    /// Undo fact changes back to `len` of the log; the names are already rolled back by the
    /// caller, but which binder is WRITABLE is derived state, so the hints involved are
    /// recomputed (idempotent on the names).
    fn restore_slots(&mut self, len: usize) {
        let mut hints: Vec<Arc<str>> = Vec::new();
        let mut levels: Vec<usize> = Vec::new();
        while self.slot_log.len() > len {
            let (l, s) = self.slot_log.pop().expect("longer than the mark");
            if l < self.slots.len() {
                let old_keys = Self::keys(&self.slots[l].b);
                let new_keys = Self::keys(&s.b);
                self.leave(l);
                if let Some(r) = self.reserved[l].take() {
                    self.taken.unreserve_quiet(&r);
                }
                self.slots[l] = s;
                self.enter(l);
                hints.extend(old_keys);
                hints.extend(new_keys);
                levels.push(l);
            }
        }
        if !hints.is_empty() {
            hints.sort_unstable();
            hints.dedup();
            levels.sort_unstable();
            levels.dedup();
            self.touch_levels(&hints, &levels);
        }
    }

    /// The innermost binder.
    pub fn push(&mut self, b: &LiveBinder) {
        let lvl = self.slots.len();
        self.taken.push(Self::placeholder());
        let mut b = b.clone();
        if b.written {
            b.age = self.next_age;
            self.next_age += 1;
        }
        self.slots.push(LiveSlot {
            b: b.clone(),
            log: self.slot_log.len(),
        });
        let b = &b;
        self.writable.push(false);
        self.reserved.push(None);
        self.enter(lvl);
        // of its namesakes only the one that was writable by the name and those inside it can
        // move; other hints its name touches, in full
        let key = Self::key(&b.hint);
        // (the binders outside the previous claimant stand only if the plain name stays held by
        // a writable binder across the push: the claimant held it, and either keeps it — the new
        // binder is not written — or the new binder takes it; a hidden claimant holds nothing)
        let from = if !b.written {
            // (not written: the rule decides it after all its namesakes — it alone moves)
            lvl
        } else {
            match self.plain_owned(&key) {
                Some(p) if !b.hidden && key == b.hint && !self.plain_kept(&key) => p,
                _ => 0,
            }
        };
        let moving = self.namesakes_from(&key, from);
        let keys = Self::keys(b);
        self.touch_with(&keys, Some((key.clone(), moving)));
    }

    /// The binder that displays exactly `key` and is writable by it, if any: while one does,
    /// before and after a change, its namesakes outside it stand (the rule decides it first and
    /// the others outermost first, each past the names already taken).
    fn plain_owned(&self, key: &Arc<str>) -> Option<usize> {
        let p = self.taken.holder(key)?.checked_sub(self.floor)?;
        (p < self.slots.len() && self.owns_its_name(p)).then_some(p)
    }

    /// Whether the plain spelling `key` is kept from this family's claimant by something outside
    /// it: a global, a level parameter, a reservation (then even the claimant is suffixed, and
    /// the order of its namesakes matters from the outermost).
    fn plain_kept(&self, key: &Arc<str>) -> bool {
        self.kept(key) || self.taken_outside(key)
    }

    /// Whether `name` is a global's, which is kept from every binder, or an own name ([`Self::own`]), which is kept from every binder
    /// but the one that is writable by it. (Also asked where the question is only what a change may affect: for that
    /// one binder the answer is too wide there, which costs a re-decision and no more.)
    fn kept(&self, name: &str) -> bool {
        self.concerns_a_binder(name) && ((self.global)(name) || self.own_or_held(name))
    }

    /// Whether the display need ask [`Self::global`] and [`Self::own`] about `name`. A bare name: always; no other module's edit can move the answer. A dotted name: only if a binder of
    /// this scope has that very hint (`mlib.M.c`, an eliminator's method for the constructor `lib.M.c`; `f.@generated`, a host's generated function, while its clauses are read). The dotted
    /// names that a print spells, `lib.M.f'`, are taken by no binder, so asking would only tie the declaration's record and its module's checked file to another module.
    fn concerns_a_binder(&self, name: &str) -> bool {
        let hinted = |key: Arc<str>| self.by_hint.get(&key).is_some_and(|v| !v.is_empty());
        !name.contains('.') || hinted(Self::key(&Arc::from(name)))
    }

    /// Whether `name` is taken by something that is not a binder of this scope displaying it
    /// (a level parameter, a reservation — quiet, or a print's fixed name): by count, so a name
    /// both displayed by a binder and reserved still reads as taken outside.
    fn taken_outside(&self, name: &str) -> bool {
        self.taken.count_of(name) > u32::from(self.taken.holder(name).is_some())
    }

    /// The binders hinted `key` at levels `from` and inward (the ones a change at `from` can
    /// move: the rule names the non-writable ones outermost first, so those outside stand).
    fn namesakes_from(&self, key: &Arc<str>, from: usize) -> Vec<usize> {
        self.by_hint
            .get(key)
            .map(|v| v[v.partition_point(|&x| x < from)..].to_vec())
            .unwrap_or_default()
    }

    /// The binder holding the NEWEST claim of `key` below `below`, by its current
    /// name or one it shadows (the one the surface scope resolves the spelling to).
    fn newest_claimant(&self, key: &Arc<str>, below: usize) -> Option<(usize, bool)> {
        // from the newest claim down (`claims`): the first whose binder is below `below`,
        // nearly always the very newest
        self.claims
            .get(key)?
            .iter()
            .rev()
            .find(|&&(_, std::cmp::Reverse(l), _)| l < below)
            .map(|&(_, std::cmp::Reverse(l), is_hint)| (l, is_hint))
    }

    /// [`Self::newest_claimant`] computed by scanning every binder of the family; the tests hold
    /// the index to it.
    #[cfg(test)]
    fn newest_claimant_by_scan(&self, key: &Arc<str>, below: usize) -> Option<(usize, bool)> {
        let mut best: Option<(u64, usize, bool)> = None;
        for &l in self.by_hint.get(key)? {
            if l >= below {
                continue;
            }
            let b = &self.slots[l].b;
            if b.written && Self::key(&b.hint) == *key && best.is_none_or(|(a, _, _)| b.age > a) {
                best = Some((b.age, l, true));
            }
            for (s, a) in &b.shadows {
                if Self::key(s) == *key && best.is_none_or(|(ba, _, _)| *a > ba) {
                    best = Some((*a, l, false));
                }
            }
        }
        best.map(|(_, l, is_hint)| (l, is_hint))
    }

    /// The binder below `below` whose written name would claim `key`: the NEWEST
    /// claim of that spelling among them (as the surface scope resolves it) — and only if that
    /// claim is the binder's own current name, not one it merely shadows (then nobody below
    /// would be writable by `key`). Whether it is then writable also needs it not hidden.
    fn owner_candidate(&self, key: &Arc<str>, below: usize) -> Option<usize> {
        self.newest_claimant(key, below)
            .and_then(|(l, is_hint)| is_hint.then_some(l))
    }

    /// Release the innermost binder, undoing every change made since it was pushed.
    pub fn pop(&mut self) {
        let lvl = self.slots.len() - 1;
        let log = self.slots[lvl].log;
        let owned_before = self
            .plain_owned(&Self::key(&self.slots[lvl].b.hint))
            .is_some();
        let was_written = self.slots[lvl].b.written;
        let popped_keys = Self::keys(&self.slots[lvl].b);
        // the name it gives up (maybe not its hint: primed, or apart from a global)
        let shown_as: Arc<str> = self.taken[self.floor + lvl].clone();
        // (its own renames and everything recomputed since: `Names::pop` rolls back to its push)
        self.taken.pop();
        // the binder leaves the indexes BEFORE anything is recomputed, so no closure reaches a
        // level the name table no longer has
        self.leave(lvl);
        let hint = Self::key(&self.slots[lvl].b.hint);
        if let Some(r) = self.reserved[lvl].take() {
            self.taken.unreserve_quiet(&r);
        }
        self.slots.pop();
        self.writable.pop();
        self.reserved.pop();
        self.restore_slots(log);
        // its name is free again: of its namesakes the next candidate becomes writable by it;
        // other hints its name touched, in full
        // (the binders outside the next claimant stand only if the plain name was held by a
        // writable binder — the popped one, or that claimant already when the popped binder was
        // not written — and the claimant, not hidden, holds it now)
        // (a binder not written was decided after all its namesakes: none of them moves)
        let moving = if !was_written {
            Vec::new()
        } else {
            let from = match self.owner_candidate(&hint, lvl) {
                Some(p) if owned_before && !self.slots[p].b.hidden && !self.plain_kept(&hint) => p,
                _ => 0,
            };
            self.namesakes_from(&hint, from)
        };
        let mut seeds = popped_keys;
        if &*shown_as != "‹hidden›" && shown_as != hint {
            seeds.push(shown_as);
        }
        self.touch_with(&seeds, Some((hint.clone(), moving)));
    }

    /// Release back to `depth` binders.
    pub fn truncate(&mut self, depth: usize) {
        while self.slots.len() > depth {
            self.pop();
        }
    }

    /// New facts for level `lvl` (a name for it arrived later, an inner binder took its name
    /// away, it was hidden): whoever that affects — under the old hint and the new — is
    /// re-decided.
    pub fn assign(&mut self, lvl: usize, b: &LiveBinder) {
        self.assign_all(std::iter::once((lvl, b)));
    }

    /// [`Self::assign`] of several levels, with one decision for all.
    pub fn assign_all<'b>(&mut self, all: impl Iterator<Item = (usize, &'b LiveBinder)>) {
        let (mut touched, mut levels) = (Vec::new(), Vec::new());
        for (lvl, b) in all {
            for k in Self::keys(&self.slots[lvl].b)
                .into_iter()
                .chain(Self::keys(b))
            {
                if !touched.contains(&k) {
                    touched.push(k);
                }
            }
            self.takes_facts(lvl, b);
            levels.push(lvl);
        }
        // (a level itself is re-decided even when it just left the indexes)
        self.touch_levels(&touched, &levels);
    }

    fn takes_facts(&mut self, lvl: usize, b: &LiveBinder) {
        self.slot_log.push((lvl, self.slots[lvl].clone()));
        self.leave(lvl);
        if let Some(r) = self.reserved[lvl].take() {
            self.taken.unreserve_quiet(&r);
        }
        let log = self.slots[lvl].log;
        let mut b = b.clone();
        // (facts built anew arrive with age 0 and stand for a NEW surface slot — an alias, a
        // remap — even when the name repeats; facts copied from the scope carry their age)
        if b.written && b.age == 0 {
            b.age = self.next_age;
            self.next_age += 1;
        }
        self.slots[lvl] = LiveSlot { b, log };
        self.enter(lvl);
    }

    /// Replay many steps, settling names once at [`Self::end_batch`] (a scope built from
    /// scratch for one goal record or message: linear in the context however names repeat).
    pub fn begin_batch(&mut self) {
        self.batch = Some(Vec::new());
    }

    /// Settle everything touched since [`Self::begin_batch`], once; what was settled is then the
    /// scope's floor — popping a binder afterward undoes nothing of it, and re-decides only what
    /// that binder's leaving affects.
    pub fn end_batch(&mut self) {
        let Some(names) = self.batch.take() else {
            return;
        };
        self.touch(&names);
        // from here the names stand: nothing of the batch is undone by a pop, and later
        // re-decisions are not logged (a batch-built scope is never restored)
        self.taken.seal_marks();
        let now = self.slot_log.len();
        for s in &mut self.slots {
            s.log = now;
        }
        self.settled = true;
    }

    /// Something about these names changed (a binder so hinted arrived, left, or changed its
    /// facts; or the name was reserved): re-decide every binder that can be affected.
    fn touch(&mut self, names: &[Arc<str>]) {
        self.touch_with(names, None);
    }

    /// As [`Self::touch`], but for the hint in `own` re-decide only the given levels of it (a
    /// push or pop knows which of its namesakes can move) — unless the closure reaches that hint
    /// again from elsewhere, when all of them are.
    fn touch_with(&mut self, names: &[Arc<str>], own: Option<(Arc<str>, Vec<usize>)>) {
        self.touch_levels_with(names, &[], own);
    }

    /// As [`Self::touch`], with `extra` levels re-decided too (a binder whose facts changed so
    /// that it left the indexes still has a name to give up).
    fn touch_levels(&mut self, names: &[Arc<str>], extra: &[usize]) {
        self.touch_levels_with(names, extra, None);
    }

    fn touch_levels_with(
        &mut self,
        names: &[Arc<str>],
        extra: &[usize],
        own: Option<(Arc<str>, Vec<usize>)>,
    ) {
        if let Some(batch) = &mut self.batch {
            batch.extend(names.iter().cloned());
            return;
        }
        // (a binder re-decided outside the indexes gives its name up: that spelling is touched)
        let mut names: Vec<Arc<str>> = names.to_vec();
        for &l in extra {
            let cur: Arc<str> = self.taken[self.floor + l].clone();
            if &*cur != "‹hidden›" {
                names.push(cur);
            }
        }
        let (mut levels, mut seen) = self.affected(&names, own);
        if !extra.is_empty() {
            levels.extend_from_slice(extra);
            levels.sort_unstable();
            levels.dedup();
        }
        // to a fixpoint: a name that moved may read into a live spelling the closure did not
        // reach (a family pushed past `x19` to `x23` meets a live `x2`); follow those
        while !levels.is_empty() {
            let moved = self.recompute(&levels);
            let mut next: Vec<Arc<str>> = Vec::new();
            for n in &moved {
                if &**n == "‹hidden›" {
                    continue;
                }
                if self.by_hint.get(n).is_some_and(|v| !v.is_empty()) && !seen.contains_key(n) {
                    next.push(n.clone());
                }
                Self::prefixes(n, &mut |p| {
                    if self.live(p) && !seen.contains_key(p) {
                        next.push(Arc::from(p));
                    }
                });
            }
            if next.is_empty() {
                break;
            }
            next.sort_unstable();
            next.dedup();
            // (the union, in the rule's order: the reached family may stand before or after the
            // ones already decided)
            let (more, seen2) = self.affected(&next, None);
            seen.absorb(seen2);
            let before = levels.len();
            levels.extend(more);
            levels.sort_unstable();
            levels.dedup();
            if levels.len() == before {
                break;
            }
        }
    }

    /// The names a recompute of `h`'s binders could newly take, given the names its moving
    /// binders hold now (`held`, given up first): the plain `h`, and the run of suffixed names
    /// `fresh` hands out past the highest suffix that stays in use — one per mover and one to
    /// spare, kept and bound names ([`Self::kept`], [`Self::bound`]) skipped as [`Self::fresh_in`] skips them. (From the suffix 2⁶³ on `fresh` may give a longer name, which begins with one of these.)
    fn candidates(&self, h: &Arc<str>, held: &[Arc<str>]) -> Vec<Arc<str>> {
        // the highest suffix of h still in use once the movers give their names up
        let mut giving: Map<u64, u32> = Map::default();
        for n in held {
            Names::readings(n, &mut |base, k| {
                if *base == **h {
                    *giving.entry(k).or_default() += 1;
                }
            });
        }
        let stays = (self.taken.suffixes_of(h))
            .find(|(k, c)| *c > giving.get(k).copied().unwrap_or(0))
            .map_or(0, |(k, _)| k);
        let mut out = vec![h.clone()];
        let mut k = stays + 1;
        let mut given = 0;
        while given < held.len() + 1 {
            k = self.past_the_bound(h, k);
            let name = Names::suffixed(h, k);
            k += 1;
            if self.kept(&name) {
                continue;
            }
            out.push(name);
            given += 1;
        }
        out
    }

    /// The first suffix from `k` on under which the text does not bind `h`. A run of bound ones is walked once: under `y0 … y3999` a thousand binders ask about `y1`.
    fn past_the_bound(&self, h: &Arc<str>, k: u64) -> u64 {
        let is_bound = |k| (self.bound)(&Names::suffixed(h, k));
        if !is_bound(k) {
            return k;
        }
        let mut runs = self.bound_runs.borrow_mut();
        let runs = runs.entry(h.clone()).or_default();
        if let Some((_, to)) = runs.range(..=k).next_back().filter(|(_, to)| k < **to) {
            return *to;
        }
        let mut to = k + 1;
        while is_bound(to) {
            to = runs.remove(&to).unwrap_or(to + 1);
        }
        runs.insert(k, to);
        to
    }

    /// A spelling something is decided on: a binder is hinted so, or it is a global's or a
    /// level parameter's name.
    fn live(&self, h: &str) -> bool {
        // (hinted, a global's, or taken outside the binders — a level parameter's name, one
        // reserved; not a name some binder merely displays: nothing is decided on that)
        self.by_hint.get(h).is_some_and(|v| !v.is_empty()) || self.kept(h) || self.taken_outside(h)
    }

    /// The closure of hints whose binders' names can interact with a change to `seeds`, and
    /// those binders' levels, ascending. A binder's name depends only on whether its hint is
    /// taken and on the taken names that read as its hint plus a suffix; so from each hint the
    /// closure follows the names its binders display now and could take next
    /// ([`Self::candidates`]) to the live spellings those names ARE or have as a prefix (`x`
    /// shadowed thirteen deep takes `x13`, which is suffix 3 of a live `x1`; `x'3` written
    /// counts as suffix 3 of `x'`), and the hint's own live prefixes. Everything reached is
    /// cleared and re-decided together by the rule, so no order between families is assumed.
    /// For the pushed or popped binder's own hint, `own` restricts which namesakes move (see
    /// `push`) unless the closure reaches that hint again from another spelling.
    fn affected(
        &self,
        seeds: &[Arc<str>],
        own: Option<(Arc<str>, Vec<usize>)>,
    ) -> (Vec<usize>, Map<Arc<str>, ()>) {
        let mut seen: Map<Arc<str>, ()> = Map::default();
        let mut work: Vec<Arc<str>> = Vec::new();
        let own_is = own.as_ref().map(|(k, _)| k.clone());
        let again = std::cell::Cell::new(false);
        let mut add = |n: &str, work: &mut Vec<Arc<str>>| {
            if !seen.contains_key(n) {
                let n: Arc<str> = Arc::from(n);
                seen.insert(n.clone(), ());
                work.push(n);
            } else if own_is.as_deref() == Some(n) {
                again.set(true);
            }
        };
        for s in seeds {
            add(&Self::key(s), &mut work);
        }
        let mut levels: Vec<usize> = Vec::new();
        while let Some(h) = work.pop() {
            let restricted = own
                .as_ref()
                .filter(|(k, _)| *k == h)
                .map(|(_, ls)| ls.clone());
            let here: Vec<usize> = match restricted {
                Some(ls) => ls,
                // (a namesake that holds no name and can take none — shadowed, not proper, not
                // the claimant — is left out: thousands of shadowed `let x` cost nothing)
                None => {
                    let claimant = self.newest_claimant(&h, self.slots.len()).map(|(l, _)| l);
                    self.by_hint
                        .get(&h)
                        .map(|v| {
                            v.iter()
                                .copied()
                                .filter(|&l| {
                                    self.slots[l].b.proper
                                        || Some(l) == claimant
                                        || self.writable[l]
                                        || &*self.taken[self.floor + l] != "‹hidden›"
                                        || self.reserved[l].is_some()
                                })
                                .collect()
                        })
                        .unwrap_or_default()
                }
            };
            // the hint's live prefixes (its being taken or freed moves their suffix count)
            Self::prefixes(&h, &mut |p| {
                if self.live(p) {
                    add(p, &mut work);
                }
            });
            // the names these binders display now, and could take next: the live spellings they
            // are, or extend
            let held: Vec<Arc<str>> = here
                .iter()
                .map(|&l| self.taken[self.floor + l].clone())
                .filter(|n| &**n != "‹hidden›")
                .collect();
            let mut names: Vec<Arc<str>> = match here.is_empty() {
                true => Vec::new(),
                false => self.candidates(&h, &held),
            };
            for cur in &held {
                if *cur != h {
                    names.push(cur.clone());
                }
            }
            for n in names {
                if n != h && self.by_hint.get(&n).is_some_and(|v| !v.is_empty()) {
                    add(&n, &mut work);
                }
                Self::prefixes(&n, &mut |p| {
                    if *p != *h && self.live(p) {
                        add(p, &mut work);
                    }
                });
            }
            // when some binder here takes a SUFFIXED name (more than the one owner, or the plain
            // name belongs to something else), every live spelling that reads as h plus a suffix
            // counts toward that suffix and is decided in order with these: taken along
            let plain_elsewhere = self.kept(&h)
                || self.taken_outside(&h)
                || here.iter().any(|&l| self.gives_way(l))
                || self
                    .taken
                    .holder(&h)
                    .is_some_and(|p| p < self.floor || !here.contains(&(p - self.floor)));
            if (here.len() >= 2 || (!here.is_empty() && plain_elsewhere))
                && let Some(exts) = self.extensions.get(&h)
            {
                for e in exts {
                    add(e, &mut work);
                }
            }
            levels.extend(here);
        }
        // (the restriction holds only while the own hint's family is alone in the closure: any
        // other spelling decided with it can change what the binders outside the claimant see —
        // then the closure is taken again, unrestricted)
        if own.is_some() && (again.get() || seen.len() > 1) {
            return self.affected(seeds, None);
        }
        levels.sort_unstable();
        levels.dedup();
        (levels, seen)
    }

    /// Decide the names of these binders by the rule: all given up, then the writable ones
    /// innermost first, then the other shown ones outermost first, in two turns — only names that change are
    /// written to the undo log ([`Names::reassign`]).
    fn recompute(&mut self, levels: &[usize]) -> Vec<Arc<str>> {
        // the writable binder of each written name: the innermost one written it —
        // writable unless hidden (every caller's `levels` keeps, for each hint it touches, the
        // claimant and everything inside it: the invariant this derivation needs)
        // who claims each spelling: the NEWEST slot among these binders' written names (current
        // and shadowed); a level is writable by the newest of ITS names that won its
        // spelling — usually its current one, else an older one the surface scope still resolves
        // to it — and is displayed by that name (every caller's `levels` keeps, for each hint
        // it touches, the claimants and everything newer: the invariant this derivation needs)
        let mut claim: Map<Arc<str>, (u64, usize)> = Map::default();
        for &l in levels {
            let b = &self.slots[l].b;
            let mut consider = |name: &Arc<str>, age: u64| {
                let e = claim.entry(name.clone()).or_insert((0, l));
                if age > e.0 {
                    *e = (age, l);
                }
            };
            if b.written {
                consider(&b.hint, b.age);
            }
            for (s, a) in &b.shadows {
                consider(s, *a);
            }
        }
        let mut shown_by: Map<usize, Arc<str>> = Map::default();
        let mut order: Vec<usize> = Vec::with_capacity(levels.len());
        for &l in levels.iter().rev() {
            let b = &self.slots[l].b;
            let mut w = false;
            if b.written && !b.hidden {
                // its names newest first: the first that won its spelling
                let wins = |name: &Arc<str>, age: u64| {
                    claim.get(name).is_some_and(|&(a, cl)| cl == l && a == age)
                };
                if wins(&b.hint, b.age) {
                    w = true;
                } else {
                    let mut older: Vec<&(Arc<str>, u64)> = b.shadows.iter().collect();
                    older.sort_by_key(|x| std::cmp::Reverse(x.1));
                    for (s, a) in older {
                        if wins(s, *a) {
                            w = true;
                            shown_by.insert(l, s.clone());
                            break;
                        }
                    }
                }
            }
            self.writable[l] = w;
            if w {
                order.push(l);
            }
        }
        let written = order.len();
        for &l in levels {
            let b = &self.slots[l].b;
            if !self.writable[l] && !b.hidden && b.proper {
                order.push(l);
            }
        }
        // (these twice: in their first turn only a hint that is free is taken)
        let mut in_the_first_turn = order.len();
        order.extend_from_within(written..);
        // a SHOWN binder named like a global holds that name reserved (before anyone is decided,
        // as the rule has it): keep the reservations in step with the facts
        for &l in levels {
            let b = &self.slots[l].b;
            // (by the name it is DISPLAYED by: a shadowed spelling when it is writable by one)
            let shown_as = shown_by.get(&l).unwrap_or(&b.hint);
            // (an own item's name is not reserved: the binder that is writable by it takes it)
            let want: Option<Arc<str>> =
                (!b.hidden && (self.writable[l] || b.proper) && (self.global)(shown_as))
                    .then(|| shown_as.clone());
            if want != self.reserved[l] {
                if let Some(r) = self.reserved[l].take() {
                    self.taken.unreserve_quiet(&r);
                }
                if let Some(w) = &want {
                    self.taken.reserve_quiet(w);
                }
                self.reserved[l] = want;
            }
        }
        let floor = self.floor;
        let clear: Vec<usize> = levels.iter().map(|&l| floor + l).collect();
        let order: Vec<usize> = order.iter().map(|&l| floor + l).collect();
        let slots = &self.slots;
        let (global, bound, writable) = (&self.global, &self.bound, &self.writable);
        let own = |n: &str| (self.own)(n) || self.held.iter().any(|it| **it == *n);
        let log = !self.settled;
        self.taken.reassign(&clear, &order, log, |names, i| {
            let first_turn = in_the_first_turn > 0;
            in_the_first_turn = in_the_first_turn.saturating_sub(1);
            if *names[i] != *"‹hidden›" {
                return names[i].clone();
            }
            let hint = shown_by
                .get(&(i - floor))
                .unwrap_or(&slots[i - floor].b.hint);
            // (an own item's name is this binder's to take only if it is the very name that the binder is writable
            // by: a suffix that it is given instead, `n'` for an `n` that is kept from it, is no such name)
            let by = writable[i - floor].then_some(&**hint);
            if by.is_some() && !global(hint) && names.held_by_a_level_alone(floor, hint) {
                return hint.clone();
            }
            let plain = Self::key(hint);
            let b = &slots[i - floor].b;
            let for_another = |n: &str| match *plain == *n {
                true => b.gives_way && !b.written,
                false => bound(n),
            };
            let kept = |n: &str| for_another(n) || global(n) || (own(n) && by != Some(n));
            if first_turn && by.is_none() {
                let waits = names.contains(&plain) || kept(&plain);
                return if waits { names[i].clone() } else { plain };
            }
            Self::fresh_in(names, &kept, hint)
        })
    }

    /// The rule's name for `hint` against `names`: the hint if free, else one past the highest
    /// suffix in use — and never a name that `kept` says is kept from the binder (told apart from it by the next
    /// suffix).
    pub(crate) fn fresh_in(
        names: &Names,
        kept: &dyn Fn(&str) -> bool,
        hint: &Arc<str>,
    ) -> Arc<str> {
        let base = Names::base_of(hint.clone());
        // `k`: the suffix to try, one past the highest that is counted on `base` (what `fresh` tries when
        // `base` is taken), and one more each time the candidate is a kept name
        let mut k = names.suffixes_of(&base).next().map_or(1, |(k, _)| k + 1);
        let mut cand = names.fresh(base.clone());
        while kept(&cand) {
            // (`base` itself, free here but kept, is followed by suffix `k`, not `k + 1`)
            if cand != base {
                k += 1;
            }
            cand = names.fresh(Names::suffixed(&base, k));
        }
        cand
    }

    fn fresh_for(&self, b: &LiveBinder) -> Arc<str> {
        // (not through `kept`, which passes over a dotted hint that no index holds)
        let kept_off = (b.gives_way && !b.written).then(|| Self::key(&b.hint));
        let for_another =
            |n: &str| kept_off.as_deref() == Some(n) || (*b.hint != *n && (self.bound)(n));
        let kept = |n: &str| for_another(n) || (self.global)(n) || self.own_or_held(n);
        Self::fresh_in(&self.taken, &kept, &b.hint)
    }

    /// Name, for the duration of one print, every unnamed binder from the context's outermost up to the innermost one that the term
    /// mentions (`mentioned`), after everything else, outermost first: also those that the term does not mention. So the name that
    /// such a binder gets hangs on the context, and not on which of them the term mentions. Otherwise two terms of one message, printed apart,
    /// could call two such binders by one name. (The name still hangs on the fixed names that the print
    /// keeps from the binders.) It costs a walk over those levels; a term that mentions no unnamed binder costs nothing. `from`: the levels below it, the outer binders, have been
    /// named by an earlier call, and keep what they got.
    fn name_late(&mut self, mentioned: &[usize], from: usize) {
        let unnamed = |s: &Self, l: usize| l < s.slots.len() && !s.shown(l);
        let Some(innermost) = (mentioned.iter().copied())
            .filter(|&l| unnamed(self, l))
            .max()
        else {
            return;
        };
        for l in from..=innermost {
            if !self.shown(l) {
                let name = self.fresh_for(&self.slots[l].b);
                self.taken.rename(self.floor + l, name);
            }
        }
    }

    /// Keep the fixed names `t` mentions from every binder for this print, but an own name ([`Self::own`]) from the binder
    /// that is writable by it: reserve them and re-decide whoever that affects (a binder named like a definition or a
    /// sort that the term prints is primed away from it). Undone by rolling `taken` back. The LABELS of record types in `t` are added to `labels` and not reserved: no
    /// binder of the context gives way to one (`Copier::collect_fixed_names_and_labels`). The caller reserves them once the context is named
    /// ([`Self::reserve_labels`]).
    fn reserve_fixed(&mut self, p: &Copier<'_>, t: TmId, labels: &mut Names) {
        let mut fixed = Names::default();
        p.collect_fixed_names_and_labels(t, &mut fixed, labels);
        let mut names: Vec<Arc<str>> = Vec::with_capacity(fixed.len());
        for i in 0..fixed.len() {
            let f: Arc<str> = fixed[i].clone();
            if self.hidden_by_a_written_binder(&f) {
                continue;
            }
            self.taken.reserve(&f);
            names.push(f);
        }
        self.touch(&names);
    }

    /// Keep `labels` from the binders of the terms that are printed next, and from them alone: nobody is re-decided. Undone by rolling `taken` back.
    fn reserve_labels(&mut self, labels: &Names) {
        (0..labels.len()).for_each(|i| self.taken.reserve(&labels[i]));
    }

    /// Whether `name` is an own name ([`Self::own`]) and a binder of this scope is writable by it: the binder keeps the name, and
    /// whoever prints the item for a reader at this scope's depth writes it whole (an opened field: as a projection; what the header
    /// brings: whole, or behind a qualifier).
    fn hidden_by_a_written_binder(&self, name: &Arc<str>) -> bool {
        self.concerns_a_binder(name) && (self.own)(name) && self.plain_owned(name).is_some()
    }

    /// A settled scope does not log its re-decisions, so the rollback that ends a print leaves
    /// a binder the print's fixed names displaced where they put it: re-decide those families
    /// (nothing to do otherwise — the rollback undid it all).
    fn after_print(&mut self, p: &Copier<'_>, t: TmId) {
        if self.settled {
            let mut fixed = Names::default();
            p.collect_fixed_names(t, &mut fixed);
            let names: Vec<Arc<str>> = (0..fixed.len()).map(|i| fixed[i].clone()).collect();
            self.after_rollback(&names);
        }
    }

    /// After a print's reservations of `names` were rolled back: in a settled scope (whose
    /// re-decisions are not logged) re-decide whom they affected; elsewhere the rollback did it.
    fn after_rollback(&mut self, names: &[Arc<str>]) {
        if self.settled {
            self.touch(names);
        }
    }

    /// A copy of the name table holding the first `depth` binders' CURRENT names (plain pushes,
    /// nothing to undo) and the fixed names of `terms` reserved above them: what printing a term
    /// scoped at a shallower point of this context needs. With it, those of the fixed names that are not reserved
    /// ([`Self::hidden_by_a_written_binder`]): the binder that holds one may lie past `depth`, where the table does
    /// not show it, and the text is still for a reader of the whole context ([`Later`]).
    fn prefix_table(&self, p: &Copier<'_>, depth: usize, terms: &[TmId]) -> (Names, Vec<Arc<str>>) {
        let mut names = self.taken.clone();
        names.truncate(self.floor);
        for l in 0..depth {
            names.push(self.taken[self.floor + l].clone());
        }
        // (each once, whatever the number of terms that hold it: the printer takes a spelling that is taken more
        // often for one that may be hidden, and asks which positions hold it)
        let (mut fixed, mut labels) = (Names::default(), Names::default());
        for &t in terms {
            p.collect_fixed_names_and_labels(t, &mut fixed, &mut labels);
        }
        let mut hidden = Vec::new();
        for i in 0..fixed.len() {
            match self.hidden_by_a_written_binder(&fixed[i]) {
                true => hidden.push(fixed[i].clone()),
                false => names.reserve(&fixed[i]),
