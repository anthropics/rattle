// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What rests on holes, on axioms and on trust.

use super::*;
pub use antt_formats::head::RestedOn;
use antt_text::hash::Sha256;

/// One axiom of a run's list ([`axioms_of`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ListedAxiom {
    /// the name of the module that declares it; empty for a text that is no module
    pub module: String,
    /// its name as declared
    pub name: String,
    /// the place of its declaring name: a place in its module's report ([`ModuleReport::placed`])
    pub at: Span,
}

impl ListedAxiom {
    /// Its whole name, which is its name in the kernel: its module's name, a dot, and its own.
    pub fn whole_name(&self) -> String {
        match self.module.is_empty() {
            true => self.name.clone(),
            false => format!("{}.{}", self.module, self.name),
        }
    }

    pub(super) fn among<'d>(
        module: &'d str,
        decls: &'d [DeclReport],
    ) -> impl Iterator<Item = ListedAxiom> + 'd {
        ListedAxiom::such(module, decls, |d| d.status == Status::Axiom)
    }

    /// Those of `decls`, the declarations of the module `module`, of which `is_such` is true.
    fn such<'d>(
        module: &'d str,
        decls: &'d [DeclReport],
        is_such: fn(&DeclReport) -> bool,
    ) -> impl Iterator<Item = ListedAxiom> + 'd {
        (decls.iter().filter(move |d| is_such(d))).map(move |d| ListedAxiom {
            module: module.to_string(),
            name: d.name.clone(),
            at: d.span,
        })
    }
}

/// The axioms that `modules` declare and those that they rest on ([`ModuleReport::rests_on`]), sorted, each once: what
/// all that these modules prove holds relative to. An axiom of a module that they import and make no use of is not among them.
pub fn axioms_rested_on<'m>(modules: impl IntoIterator<Item = &'m ModuleReport>) -> Vec<RestedOn> {
    let all: std::collections::BTreeSet<RestedOn> = (modules.into_iter())
        .flat_map(|m| declared_or_rested_on(&m.name, &m.decls, &m.rests_on))
        .collect();
    all.into_iter().collect()
}

/// The kernel's trust report, with `rested_on` in place of the axioms that the session holds: those go by which modules were opened, not
/// by what rests on them. In the list they come after the definitions that were admitted with holes. Those, what came on trust and the items in whose checks native
/// code answered go by name: the order in which a session admits modules varies with `-j` and the cache. `table` is the table of the same run.
#[expect(
    clippy::disallowed_methods,
    reason = "asked when a run is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub fn trust_over(
    globals: &Globals,
    table: &Table,
    rested_on: &[RestedOn],
) -> antt_terms::globals::TrustReport {
    let mut trust = globals.trust_report();
    (trust.assumed).retain(|name| (globals.lookup(name)).is_none_or(|d| !table.is_an_axiom(d.0)));
    sort_by_name(&mut trust);
    trust.native_answers.sort_by(|a, b| a.item.cmp(&b.item));
    (trust.assumed).extend(rested_on.iter().map(|axiom| axiom.whole_name().into()));
    trust
}

/// The kernel lists by ids, which go by which hand came first.
pub(super) fn sort_by_name(trust: &mut antt_terms::globals::TrustReport) {
    trust.assumed.sort();
    trust.on_trust.sort();
    trust.withheld.sort();
}

/// The kernel's trust report of `globals`, without those of [`BUILT_IN_AXIOMS`] on which nothing rests but what is built in. It walks every item.
#[expect(
    clippy::disallowed_methods,
    reason = "asked between groups or when a run is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub fn trust_but_for_idle_axioms(globals: &Globals) -> antt_terms::globals::TrustReport {
    let known = Known::default();
    let mut used = std::collections::BTreeSet::new();
    for item in globals.item_refs() {
        if builtin_module_of(crate::artifact::item_name(globals, item), &[]).is_none() {
            used.extend(rests_on(globals, &known, item).iter().copied());
        }
    }
    let mut trust = globals.trust_report();
    trust.assumed.retain(|name| {
        !BUILT_IN_AXIOMS.contains(&&**name)
            || (globals.lookup(name)).is_some_and(|d| used.contains(&d.0))
    });
    sort_by_name(&mut trust);
    trust
}

/// The axioms among `decls`, the declarations of the module `module`, and then `rests_on`.
pub(super) fn declared_or_rested_on<'m>(
    module: &'m str,
    decls: &'m [DeclReport],
    rests_on: &'m [RestedOn],
) -> impl Iterator<Item = RestedOn> + 'm {
    let declared = ListedAxiom::among(module, decls).map(|a| RestedOn {
        module: a.module,
        name: a.name,
    });
    declared.chain(rests_on.iter().cloned())
}

/// Every axiom that `modules` declare, in their order and in each module's own, whether or not anything rests on it. Given
/// all the modules that a run reports, it has every axiom that the run's imports reach.
///
/// It goes by the reports and not by the session ([`antt_terms::Globals::trust_report`] knows only what was opened). A module that
/// the run elaborated has a row for each declaration. One that was taken from the cache, loaded or left unopened, has the
/// rows of its file's `--@ axioms` line, which the file's writer holds to the items of the body, and so does whoever loads the whole body; whoever loads single
/// items of it refuses one with no body that the line lacks (`crate::artifact`, AXIOMS).
pub fn axioms_of(modules: &[ModuleReport]) -> Vec<ListedAxiom> {
    (modules.iter())
        .flat_map(|m| ListedAxiom::among(&m.name, &m.decls))
        .collect()
}

/// Every declaration of `modules` that stands with no body ([`DeclReport::assumed`]), in the order of [`axioms_of`]: the axioms, and in a run under
/// `--allow-holes` the declarations that stand in by their signatures, for their holes or with their bodies refused. It is [`antt_terms::globals::TrustReport::assumed`] with each
/// name's module beside it, but made of the reports. So it also has the rows of a module that was left unopened, of which the kernel holds
/// nothing. And it has all of the kernel's list but [`BUILT_IN_AXIOMS`] only if it is given every report of the run: of a [`LibraryChecked`], those of
/// [`LibraryChecked::opened_for_nothing`] too. (A checked file's own declarations stand in no module's report: [`Checked::decls`].)
pub fn assumed_of(modules: &[ModuleReport]) -> Vec<ListedAxiom> {
    (modules.iter())
        .flat_map(|m| ListedAxiom::such(&m.name, &m.decls, |d| d.assumed))
        .collect()
}

/// One kernel item that a run took on trust ([`on_trust_of`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OnTrust {
    /// the name of the module that it is an item of: whose checked file, record or part brought it
    pub module: String,
    /// Its name in the kernel, after the module's name and a dot; a data declaration's is that of its first sort. It need not be a name
    /// that the module declares, and may hold dots: antt makes items of its own for a declaration.
    pub name: String,
    /// which item of the session's kernel it is
    pub item: antt_terms::globals::ItemRef,
}

impl OnTrust {
    /// Its whole name, which is its name in the kernel and in [`antt_terms::globals::TrustReport::on_trust`]: its module's name, a dot, and its own.
    pub fn whole_name(&self) -> String {
        format!("{}.{}", self.module, self.name)
    }
}

/// [`antt_terms::globals::TrustReport::on_trust`] with each item's module: every item that the session holds and that its kernel did not
/// check, by their whole names. `globals` and `table` are those of one run: the two fields of a [`LibraryChecked`] or of a [`Checked`].
/// ([`entry::Finished`] hands out no table, so this cannot be asked of it.) The module was noted as the item came in, from a checked file, a
/// record or a part (`crate::carried`): nothing is read off the name. It may be one of [`LibraryChecked::opened_for_nothing`]. That each item
/// is listed is held at the end of every run of a build with debug assertions; that it is listed under the right module, by antt's unit tests alone.
///
/// # Panics
/// In every build, if the session holds an item on trust of which no module was noted, or whose name does not begin with that module's. That is a fault
/// in antt; or `table` is not the table of the run that filled `globals`; or the caller has itself put items into `globals` on trust.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "asked when a run is over, for an answer that is handed out: nothing that is saved goes by it"
)]
pub fn on_trust_of(globals: &Globals, table: &Table) -> Vec<OnTrust> {
    use antt_terms::globals::ItemRef;
    // (how an item came in, and the name by which the kernel's list has it)
    let admitted = |item: ItemRef| {
        Some(match item {
            ItemRef::Def(d) => globals.def(d).map(|d| (d.admission, &d.name))?,
            ItemRef::Data(x) => {
                (globals.data(x)).and_then(|x| Some((x.admission, &x.sorts.first()?.name)))?
            }
            ItemRef::Record(r) => globals.record(r).map(|r| (r.admission, &r.name))?,
        })
    };
    let listed = |item: ItemRef| {
        let (_, whole) = admitted(item).filter(|(admission, _)| admission.is_trusted())?;
        let fault = |what: String| -> ! {
            panic!(
                "a fault in antt, not in your text: the kernel holds `{}`, which it did not check, and {what}. So what this run took \
                 on trust cannot be told by module. Please report this message to antt's maintainers",
                crate::names::shown(whole)
            )
        };
        let Some(module) = table.taken_on_trust_with(item) else {
            fault("no module's checked file, record or part is noted as having brought it".into())
        };
        // (the loader refused any other name, so this fails only if the note is wrong)
        let Some(name) = (whole.strip_prefix(module)).and_then(|rest| rest.strip_prefix('.'))
        else {
            fault(format!(
                "it is noted as brought by the module `{module}`, whose name does not begin its own"
            ))
        };
        Some(OnTrust {
            module: module.to_string(),
            name: name.to_string(),
            item,
        })
    };
    let mut all = Vec::from_iter(globals.item_refs().filter_map(listed));
    all.sort_by_cached_key(OnTrust::whole_name);
    all
}

/// With debug assertions a run ends by asking [`on_trust_of`], and holds the answer to the kernel's own list name by name. Nobody in antt asks
/// otherwise, so without this a load that notes nothing would first be met by a host. It reads, and can only panic. It compares whole names, so
/// it does not see an item that is told as an item of a module whose name begins its own module's.
#[expect(
    clippy::disallowed_methods,
    reason = "asked when a run is over, to hold one list of what came in on trust to the other; nothing that is saved goes by it"
)]
pub(crate) fn audit_what_came_on_trust(globals: &Globals, table: &Table) {
    if cfg!(debug_assertions) {
        let listed: Vec<String> = (on_trust_of(globals, table).iter())
            .map(OnTrust::whole_name)
            .collect();
        let mut kernels = globals.trust_report().on_trust;
        kernels.sort();
        assert!(
            listed
                .iter()
                .map(String::as_str)
                .eq(kernels.iter().map(|name| &**name)),
            "a fault in antt, not in your text: what came in on trust, told by module, is not what the kernel lists: {listed:?} against {kernels:?}"
        );
    }
}

/// Holds the reports of a run to its kernel, when the run is over: each definition that the session holds with no body has a row
/// that says so, an axiom's or a hole's. `rows`: every report that the run made, each with the prefix of its module's names in the
/// kernel; those of modules that are then left out of what the run returns too, whose items the session still holds. `from`: how
/// many of the kernel's definitions an earlier call has been through. In
/// every build, since an assumption that nobody is told of is the one fault that a list of axioms may not have.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "asked once, when a run is over, to hold its reports to what the kernel holds; nothing that is saved goes by it"
)]
pub(crate) fn hold_the_rows_to_the_kernel<'d>(
    globals: &Globals,
    from: usize,
    rows: impl Iterator<Item = (String, &'d [DeclReport])>,
) {
    let mut bodyless = (globals.defs().from(from).flatten())
        .filter(|d| d.body.is_assumed() && !BUILT_IN_AXIOMS.contains(&&*d.name));
    let Some(first) = bodyless.next() else {
        return;
    };
    let told: Set<String> = rows
        .flat_map(|(prefix, decls)| {
            (decls.iter().filter(|d| d.assumed)).map(move |d| format!("{prefix}{}", d.name))
        })
        .collect();
    for d in std::iter::once(first).chain(bodyless) {
        assert!(
            told.contains(&*d.name),
            "a fault in antt, not in your text: the kernel holds `{}` with no body, and no report of this run says that it is \
             an axiom or has holes. The check stops here and gives no verdict. Please report this message to antt's maintainers",
            crate::names::shown(&d.name)
        );
    }
}

/// What parts, in a line of the record, the rows of what rests on a hole from [`MayRest::saying`].
pub(super) const BEHIND_THE_ROWS: char = '\u{1e}';

/// Half of a SHA-256. A checksum would not do: a text chooses its holes' names, and could make two states come out alike.
fn half(sum: Sha256) -> u128 {
    u128::from_le_bytes(*sum.finish().0.first_chunk().expect("it has 32 bytes"))
}

impl MayRest {
    /// A sum of all that decides what the items of a checked file rest on: the file itself, and the holes under each item of another module that it needs (`beneath`, by that module's name).
    pub(super) fn mark<'a>(
        head: crate::artifact::Head<'_>,
        directory: &crate::by_need::Directory,
        beneath: &dyn Fn(&str) -> Option<&'a MayRest>,
    ) -> u128 {
        let mut sum = Sha256::new();
        sum.str(head.seal());
        let beneath: Vec<_> = directory.modules.iter().map(|m| beneath(m)).collect();
        for (module, name) in &directory.outside {
            if let Some(holes) = beneath[*module as usize].and_then(|it| it.items.get(name)) {
                sum.str(&directory.modules[*module as usize]);
                sum.str(name);
                sum.bytes(&holes.to_le_bytes());
            }
        }
        half(sum)
    }

    /// A sum of `items`; 0 if there is none.
    pub(super) fn sum(&self) -> u128 {
        let mut sum = Sha256::new();
        for (name, holes) in &self.items {
            sum.str(name);
            sum.bytes(&holes.to_le_bytes());
        }
        if self.items.is_empty() { 0 } else { half(sum) }
    }

    /// For the module's line, under `mark`.
    pub(super) fn saying(&self, mark: u128) -> String {
        let said = serde_json::to_string(&(mark, &self.items)).expect("names and numbers");
        format!("{BEHIND_THE_ROWS}{said}")
    }

    /// What `line` says of a module, with the rows, and the mark under which it was said.
    pub(super) fn as_said(line: &str) -> Option<(MayRest, &str)> {
        let (rows, said) = line.split_once(BEHIND_THE_ROWS)?;
        let (mark, items) = serde_json::from_str(said).ok()?;
        let said = Some(mark);
        Some((MayRest { items, said }, rows))
    }

    /// Of the module `k`, which is in the kernel: made from source, or loaded whole. `since`: how many items had come as
    /// its turn began. Here the answer is the kernel's own ([`rests_on`]), and holds no more than rests on a hole.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "asked after a module's turn, for the reports' depends_on_holes; the record keeps the answer under a mark of all that decides it"
    )]
    pub(super) fn of_the_kernel(
        globals: &Globals,
        table: &Table,
        known: &mut RestsOn,
        k: usize,
        since: usize,
    ) -> MayRest {
        use antt_terms::globals::ItemRef;
        let mut it = MayRest::default();
        // (the kernel does not tell a hole from an axiom: [`crate::elab::Shared::axioms`] does)
        let is_a_hole = |d: u32| !table.is_an_axiom(d);
        let came = table.came_since(globals, since).into_iter();
        for item in came.filter(|it| table.whose(*it) == Some(Some(k))) {
            let stands_in = matches!(item, ItemRef::Def(d) if is_a_hole(d.0) && globals.def(d).is_some_and(|x| x.body.is_assumed()));
            let under = rests_on(globals, &known.known, item);
            let def = |&d: &u32| globals.def(antt_terms::syntax::DefId(d));
            let holes = under.iter().filter(|&&d| is_a_hole(d)).filter_map(def);
            let holes: std::collections::BTreeSet<&str> = holes.map(|hole| &*hole.name).collect();
            if stands_in || !holes.is_empty() {
                let mut sum = Sha256::new();
                sum.str(&format!("{stands_in} {holes:?}"));
                let name = crate::artifact::item_name(globals, item).to_string();
                it.items.insert(name, half(sum));
            }
        }
        it
    }
}

impl RestsOn {
    /// How many of the kernel's definitions have no body. Each is looked at once, when it is first there:
    /// [`entry::Entry::submit`] asks after every group, and a walk over all of them each time would make a session cost the
    /// square of its size. The count leans on a definition's body never changing, and on being asked for between groups
    /// only: what a group has brought the kernel can be withdrawn until the group is closed, and not after.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "asked after a group or a module, for the report's depends_on_holes, which is settled anew in every run and never stored"
    )]
    fn with_no_body(&mut self, globals: &Globals) -> usize {
        let defs = globals.defs();
        self.with_no_body += (defs.from(self.looked_at).flatten())
            .filter(|d| d.body.is_assumed())
            .count();
        self.looked_at = defs.len();
        self.with_no_body
    }
}

impl RestsOn {
    /// The axioms that `items` rest on, sorted, each once; with `themselves`, those of `items` that are axioms too.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked after a group or a module. What a checked file keeps of it is held by reads of its own (ReadKind::RestsOn)"
    )]
    pub(super) fn axioms(
        &self,
        (globals, table): (&Globals, &Table),
        items: impl IntoIterator<Item = antt_terms::globals::ItemRef>,
        themselves: bool,
    ) -> Vec<RestedOn> {
        // (nearly every session: nothing is walked)
        if table.with_no_body()[1] == 0 {
            return Vec::new();
        }
        let mut under = std::collections::BTreeSet::new();
        for item in items {
            under.extend(rests_on(globals, &self.known, item).iter().copied());
            if themselves && let antt_terms::globals::ItemRef::Def(d) = item {
                under.insert(d.0);
            }
        }
        // (the kernel does not tell a hole from an axiom: [`crate::elab::Shared::axioms`] does)
        let mut axioms: Vec<RestedOn> = (under.iter().filter(|d| is_an_axiom(globals, table, **d)))
            .map(|&d| axiom_named(globals, table, d))
            .collect();
        axioms.sort();
        axioms
    }

    /// [`ModuleReport::rests_on`] of a module with the items `own`, which passes on the items `passed_on` of other modules.
    pub(super) fn of_a_module(
        &self,
        session: (&Globals, &Table),
        own: &[antt_terms::globals::ItemRef],
        passed_on: &[antt_terms::globals::ItemRef],
    ) -> Vec<RestedOn> {
        let mut all = self.axioms(session, own.iter().copied(), false);
        all.extend(self.axioms(session, passed_on.iter().copied(), true));
        all.sort();
        all.dedup();
        all
    }

    /// The axioms that `item` rests on, as the kernel holds them.
    pub(super) fn axioms_under(
        &self,
        (globals, table): (&Globals, &Table),
        item: antt_terms::globals::ItemRef,
    ) -> Vec<antt_terms::syntax::DefId> {
        let under = rests_on(globals, &self.known, item);
        let axioms = under.iter().filter(|d| is_an_axiom(globals, table, **d));
        axioms.map(|d| antt_terms::syntax::DefId(*d)).collect()
    }

    /// What a [`crate::records::ReadKind::RestsOn`] read of `item` sees now.
    pub(super) fn as_read(
        &self,
        session: (&Globals, &Table),
        item: antt_terms::globals::ItemRef,
    ) -> antt_text::hash::Digest {
        hash_of_axioms(&self.axioms(session, [item], true))
    }

    /// [`RestsOn::as_read`] for many items at one time: those that rest on the same share the work.
    #[expect(clippy::disallowed_methods, reason = "as `RestsOn::axioms`")]
    pub(super) fn all_as_read(
        &self,
        session: (&Globals, &Table),
    ) -> impl FnMut(antt_terms::globals::ItemRef) -> antt_text::hash::Digest {
        use antt_terms::globals::ItemRef;
        let (mut seen, table) = (Map::new(), session.1);
        move |item| match item {
            _ if table.with_no_body()[1] == 0 => crate::records::NAME_FREE,
            ItemRef::Def(d) if table.is_an_axiom(d.0) => self.as_read(session, item),
            _ => *(seen.entry(rests_on(session.0, &self.known, item)))
                .or_insert_with(|| self.as_read(session, item)),
        }
    }
}

/// Of a definition with no body that no row has told of yet it is not known.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "as RestsOn::axioms"
)]
fn is_an_axiom(globals: &Globals, table: &Table, d: u32) -> bool {
    let def = globals.def(antt_terms::syntax::DefId(d));
    assert!(
        table.assumed_as(d).is_some() || !def.is_some_and(|it| it.body.is_assumed()),
        "a fault in antt, not in your text: it is not known whether a definition with no body is an axiom; please report this"
    );
    table.is_an_axiom(d)
}

/// The axiom that the kernel holds at `d`. Its kernel name is its module's name, a dot, and its declared name.
#[expect(
    clippy::disallowed_methods,
    reason = "an axiom's name, for a list of axioms: as RestsOn::axioms"
)]
fn axiom_named(globals: &Globals, table: &Table, d: u32) -> RestedOn {
    let whole = (globals.def(antt_terms::syntax::DefId(d)))
        .expect("what something admitted rests on is there")
        .name
        .to_string();
    let (_, name) = (table.assumed_as(d)).expect("an axiom's name is noted where it comes in");
    let module = (whole.strip_suffix(&**name)).expect("a kernel name ends with the declared name");
    RestedOn {
        module: module.strip_suffix('.').unwrap_or(module).to_string(),
        name: name.clone(),
    }
}

/// The hash of a [`crate::records::ReadKind::RestsOn`] read that saw `axioms`, which are sorted.
pub(crate) fn hash_of_axioms(axioms: &[RestedOn]) -> antt_text::hash::Digest {
    if axioms.is_empty() {
        return crate::records::NAME_FREE;
    }
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt axioms rested on");
    for axiom in axioms {
        h.bytes(axiom.module.as_bytes());
        h.bytes(axiom.name.as_bytes());
    }
    h.finish()
}

/// The kernel item that [`crate::artifact::item_name`] calls `name`.
#[expect(
    clippy::disallowed_methods,
    reason = "the cache's own code: it puts a recorded question again"
)]
pub(super) fn item_named(globals: &Globals, name: &str) -> Option<antt_terms::globals::ItemRef> {
    use antt_terms::globals::{DataName, ItemRef};
    let a_type = || match globals.lookup_data(name)? {
        DataName::Sort(s) => Some(ItemRef::Data(s.data)),
        DataName::Record(r) => Some(ItemRef::Record(r)),
    };
    globals.lookup(name).map(ItemRef::Def).or_else(a_type)
}

/// The kernel items that came in since `mark` and that no checked file, record or part of a module but those of `own` brought.
#[expect(
    clippy::disallowed_methods,
    reason = "for the list of a report that no file keeps: the checked file's, an entry's, a part's"
)]
