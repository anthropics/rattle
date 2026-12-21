// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scope-checking tests (spec §3): names to binders and globals, operators and
//! left-hand sides through their declared fixities, patterns, the resolution table — driven by
//! a fake session that admits every group by handing out fresh global ids.

use crate::ast::*;
use crate::parse_file;
use crate::scope::*;
use crate::token::TokIx;
use antt_text::atoms::Unmarked;

/// Admits everything: a function becomes a `Def`, a data declaration a `Sort` and its
/// constructors, a record a `Record` and its fields. The same walk as `session.rs`'s syntactic
/// admitter, kept separate as the scope checker's own oracle (these tests also import names,
/// which the session does not do yet). The clause compiler's tests drive it too.
pub(super) struct FakeSession {
    pub(super) file: FileId,
}

thread_local! {
    /// What [`FakeSession`] says of the `open` line that it was offered last: for each name the last field so labeled.
    static FIELDS_OPENED: std::cell::RefCell<Option<FieldsOpened>> = const { std::cell::RefCell::new(None) };
    /// The tokens of the text that was scoped last, with those that the scope check made: the labels of `r.f`.
    static LAST_SCOPED: std::cell::RefCell<Option<crate::token::Tokens>> = const { std::cell::RefCell::new(None) };
}

impl Admit for FakeSession {
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        FIELDS_OPENED.take()
    }

    fn admit(
        &mut self,
        s: Toks<'_>,
        globals: &mut GlobalTable,
        g: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        if let ScopedKind::Open { names, .. } = &g.kind {
            let field = |n: &OpenedName| {
                let at = (globals.entries.iter()).rposition(|e| {
                    matches!(e.kind, GlobalKind::Field { .. }) && e.name == s.text(n.field)
                });
                let row = at.map(|at| GlobalId(at as u32));
                let labels = Vec::new();
                FieldOpened {
                    row,
                    labels,
                    fixity: None,
                }
            };
            FIELDS_OPENED.set(Some(names.iter().map(field).collect()));
        }
        let mut out = Vec::new();
        let file = self.file;
        let mut add = |tok: TokIx, kind: GlobalKind, globals: &mut GlobalTable| {
            let e = GlobalEntry {
                name: s.text(tok).to_string(),
                kind,
                site: Site {
                    file,
                    span: s.span(tok),
                },
            };
            let id = globals.push(e);
            out.push((tok, id));
            id
        };
        fn walk(
            g: &Scoped,
            add: &mut dyn FnMut(TokIx, GlobalKind, &mut GlobalTable) -> GlobalId,
            globals: &mut GlobalTable,
        ) {
            match &g.kind {
                ScopedKind::Function { name, .. } => {
                    add(*name, GlobalKind::Def, globals);
                }
                ScopedKind::Data(d) => {
                    let sort = add(d.name, GlobalKind::Sort, globals);
                    for c in &d.cons {
                        for &n in &c.names {
                            add(n, GlobalKind::Con { sort }, globals);
                        }
                    }
                }
                ScopedKind::Record(r) => {
                    let rec = add(r.name, GlobalKind::Record, globals);
                    for (k, (f, _)) in r.fields.iter().enumerate() {
                        add(
                            *f,
                            GlobalKind::Field {
                                record: rec,
                                index: k as u32,
                                fixity: r.field_fixities[k],
                                public: r.field_public[k],
                                opened: r.opened(k),
                            },
                            globals,
                        );
                    }
                }
                ScopedKind::Mutual(ms) => {
                    for m in ms {
                        walk(m, add, globals);
                    }
                }
                ScopedKind::Ruleset { name, .. } => {
                    add(*name, GlobalKind::Set, globals);
                }
                ScopedKind::Open { defines, .. } => {
                    if let Some(name) = defines {
                        add(*name, GlobalKind::Def, globals);
                    }
                }
            }
        }
        walk(g, &mut add, globals);
        Ok(out)
    }
}

pub(super) fn scope(src: &str) -> Result<(Vec<Scoped>, Vec<Resolution>, GlobalTable), String> {
    let (toks, cst) =
        parse_file(src, antt_terms::StackBudget::UNLIMITED).map_err(|e| e.render(src))?;
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    let groups = s
        .file(&cst.file, &mut sess)
        .map_err(|e| format!("{}: {}", e.span.start, e.message.finding()))?;
    // a group's scope error no longer stops the file; for these tests the first one recorded is
    // the file's error all the same
    if let Some(e) = s.errors.first() {
        return Err(format!("{}: {}", e.span.start, e.message.finding()));
    }
    let res = s.finish();
    LAST_SCOPED.set(Some(toks));
    Ok((groups, res, globals))
}

fn scope_err(src: &str) -> String {
    match scope(src) {
        Err(e) => e,
        Ok(_) => panic!("expected a scope error for:\n{src}"),
    }
}

/// Every scope error the file's groups recorded, in order (the file goes on after each).
fn scope_errs(src: &str) -> Vec<String> {
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    if let Err(e) = s.file(&cst.file, &mut sess) {
        return vec![e.message.finding()];
    }
    s.errors.iter().map(|e| e.message.finding()).collect()
}

/// What a dotted name is told that may be meant for a module's whole path and leads nowhere. In a text that the loader has looked through
/// ([`Scoper::with_mentioned`]): that no module is found by the path, and how such a path is made; of the file's own module, that no such name is declared
/// above. In any other text, the older advice: a `use` line has to name the module; and there the own module's path is not read.
/// After `unfold` and on an `unfolding` line the first kind of text gets the same advice, and the other kind none: nothing was fetched for it.
#[test]
fn a_path_that_leads_nowhere_is_told_by_whether_the_loader_has_looked() {
    let told = |scanned: bool, src: &str| {
        let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let mut globals = GlobalTable::default();
        let stack = antt_terms::StackBudget::UNLIMITED;
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack).named("lib.Own");
        if scanned {
            s = s.with_mentioned(Vec::new());
        }
        let mut sess = FakeSession { file: FileId(0) };
        s.file(&cst.file, &mut sess).expect("the file goes on");
        s.errors[0].message.clone()
    };
    // (the clause on a whole path, as data: in the finding of a term's name, or as an entry behind the refusal of a name on a line)
    use crate::matter::scope::{Finding, FurtherOfADottedName, WholePath};
    use crate::matter::{Added, Matter};
    let clause = |message: &crate::message::Message| -> Option<WholePath> {
        let Some(Matter::Scope(finding)) = message.matter() else {
            panic!("no matter: {message}")
        };
        match (&**finding, message.added()) {
            (Finding::NothingBeforeTheDotIsInScope { what }, []) => match &what.further {
                FurtherOfADottedName::MayBeAWholePath { path } => Some((**path).clone()),
                other => panic!("{other:?}"),
            },
            (Finding::NotInScope { .. }, [Added::OfAWholePath { path }]) => Some((**path).clone()),
            (Finding::NotInScope { .. }, []) => None,
            other => panic!("{other:?}"),
        }
    };
    let spelled = |item: &crate::matter::NamedItem| item.spelled().to_string();
    match clause(&told(true, "t : Type 1\nt = lib.Nope.x\n")) {
        Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope"),
        other => panic!("{other:?}"),
    }
    for (src, is_hidden) in [
        (
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n",
            false,
        ),
        (
            "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n",
            true,
        ),
    ] {
        match clause(&told(false, src)) {
            Some(WholePath::OfTheModuleAtHand { item, hidden }) => {
                assert_eq!((&*spelled(&item), hidden), ("it", is_hidden), "{src}")
            }
            other => panic!("{src}: {other:?}"),
        }
    }
    // (the branch where something else of that name hides the item: no other test spells it whole)
    assert!(
        told(false, "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n")
            .to_string()
            .ends_with("this module's own path cannot stand in a term: `it` is declared in this module, but here another `it` hides it (a variable, a `where`-bound function or a name that an `open` line brings): give that one another name, and write `it`"),
    );
    // (the line's own name is free; it is taken; it is also the path's first name)
    for (src, whole, line_as, last, taken, first_is_last) in [
        (
            "t : Type 1\nt = lib.Nope.x\n",
            "lib.Nope",
            None,
            "Nope",
            false,
            false,
        ),
        (
            "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n",
            "lib.Nope",
            Some("X"),
            "Nope",
            true,
            false,
        ),
        (
            "t : Type 1\nt = lib.lib.x\n",
            "lib.lib",
            None,
            "lib",
            false,
            true,
        ),
    ] {
        match clause(&told(false, src)) {
            Some(WholePath::WantsALine {
                path,
                item,
                add,
                last_name,
                last_name_is_taken,
                first_name_is_the_last,
            }) => {
                assert_eq!(
                    (&*spelled(&path), &*spelled(&item), &*spelled(&last_name)),
                    (whole, "x", last),
                    "{src}"
                );
                assert_eq!(
                    (&*add.module, add.renamed.as_deref()),
                    (whole, line_as),
                    "{src}"
                );
                assert_eq!(
                    (last_name_is_taken, first_name_is_the_last),
                    (taken, first_is_last),
                    "{src}"
                );
            }
            other => panic!("{src}: {other:?}"),
        }
    }
    assert!(
        told(false, "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n")
            .to_string()
            .ends_with("names the module; `Nope` means something else here, so choose a name that is free here, say `X`: add `use lib.Nope as X`, and write `X.x` or the path as it stands"),
    );
    assert!(
        told(false, "t : Type 1\nt = lib.lib.x\n")
            .to_string()
            .ends_with("names the module: add `use lib.lib`, and write `lib.x`"),
    );
    for src in [
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
    ] {
        match clause(&told(true, src)) {
            Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope", "{src}"),
            other => panic!("{src}: {other:?}"),
        }
        assert_eq!(clause(&told(false, src)), None, "{src}");
    }
    let told = |scanned: bool, src: &str| told(scanned, src).to_string();
    let found = "`lib.Nope.x`: no module, record or data type `lib.Nope` is in scope; ";
    assert_eq!(
        told(true, "t : Type 1\nt = lib.Nope.x\n"),
        format!(
            "{found}no module is found by the path `lib.Nope`: a path begins with a `mod` child of this module, with a module that a `use` line brings, or with the name of this file's library or of a library that it declares as a dependency, and goes down by `mod` lines"
        )
    );
    assert!(
        told(
            true,
            "t : Type 1\nt = lib.Own.later\n\nlater : Type 1\nlater = Type 0\n"
        )
        .starts_with("`lib.Own.later`: no `later` is declared above this line in this module"),
    );
    assert!(
        told(
            false,
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n"
        )
        .ends_with("this module's own path cannot stand in a term: `it` is declared in this module: write `it`"),
    );
    assert!(
        told(false, "t : Type 1\nt = lib.Nope.x\n")
            .ends_with("only if a `use` line of this file names the module: add `use lib.Nope`, and write `Nope.x` or the path as it stands"),
    );
    for src in [
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
    ] {
        assert!(
            told(true, src).starts_with(
                "`lib.Nope.x` is not in scope; no module is found by the path `lib.Nope`: "
            ),
            "{src}"
        );
        assert_eq!(told(false, src), "`lib.Nope.x` is not in scope", "{src}");
    }
}

/// Which tree a file's own whole path makes. Where a `mod _` block that is still open declares the item, it is the head that means the
/// item as other modules see it, shown `^f` here. Anywhere else the place shares no block with the item, and the tree is the bare name's, `f`. A `ruleset` takes
/// nothing of its blocks. A projection function or a derived definition goes by the block of its record or data type; a point constructor takes nothing of the blocks.
#[test]
fn an_own_path_makes_the_bare_names_tree_where_no_open_block_declares_the_item() {
    let src = "top : Type 1\ntop = Type 0\n\n\
               at-the-top : Type 1\nat-the-top = lib.Own.top\n\n\
               mod _ (A : Type 0) where\n\
               \x20 f : Type 1\n  f = Type 0\n\n\
               \x20 ruleset S = (f)\n\n\
               \x20 of-the-file : Type 1\n  of-the-file = lib.Own.top\n\n\
               \x20 in-its-block : Type 0 → Type 1\n  in-its-block = lib.Own.f\n\n\
               \x20 ruleset T = (lib.Own.S)\n\n\
               \x20 data N : Type 0 where\n    z : N\n\n\
               \x20 record R : Type 0 where\n    p : A\n\n\
               \x20 derived-in-its-block : Type 1\n  derived-in-its-block = lib.Own.N.no_confusion\n\n\
               \x20 projection-in-its-block : Type 1\n  projection-in-its-block = lib.Own.R.p\n\n\
               \x20 constructor-in-its-block : Type 1\n  constructor-in-its-block = lib.Own.N.z\n\n\
               \x20 mod _ (B : Type 0) where\n    g : Type 1\n    g = Type 0\n\n\
               \x20   of-the-outer : Type 0 → Type 1\n    of-the-outer = lib.Own.f\n\n\
               \x20 of-the-closed-inner : Type 0 → Type 0 → Type 1\n  of-the-closed-inner = lib.Own.g\n\n\
               after-its-block : Type 0 → Type 1\nafter-its-block = lib.Own.f\n\n\
               derived-after-its-block : Type 1\nderived-after-its-block = lib.Own.N.no_confusion\n\n\
               projection-after-its-block : Type 1\nprojection-after-its-block = lib.Own.R.p\n\n\
               mod _ (C : Type 0) where\n  in-another-block : Type 0 → Type 1\n  in-another-block = lib.Own.f\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let stack = antt_terms::StackBudget::UNLIMITED;
    let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
        .named("lib.Own")
        .with_mentioned(Vec::new());
    let mut sess = FakeSession { file: FileId(0) };
    let groups = s.file(&cst.file, &mut sess).expect("the file goes on");
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new());
    drop(s);
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let body = |name: &str| {
        let g = fun(&groups, name, &txt);
        show(&globals, src, &g.ast, clauses_of(g)[0].body)
    };
    for (name, tree) in [
        ("at-the-top", "top"),
        ("of-the-file", "top"),
        ("in-its-block", "^f"),
        ("of-the-outer", "^f"),
        ("of-the-closed-inner", "^g"),
        ("after-its-block", "f"),
        ("in-another-block", "f"),
        ("derived-in-its-block", "^N.NoConfusionFn"),
        ("projection-in-its-block", "^p"),
        ("constructor-in-its-block", "z"),
        ("derived-after-its-block", "N.NoConfusionFn"),
        ("projection-after-its-block", "p"),
    ] {
        assert_eq!(body(name), tree, "{name}");
    }
    // (the entry of the set `T`, inside the block that declares `S`)
    let set = (groups.iter())
        .find(|g| matches!(&g.kind, ScopedKind::Ruleset { name, .. } if txt(*name) == "T"))
        .expect("the set");
    let heads: Vec<&Head> = (0..set.ast.len() as u32)
        .filter_map(|k| match set.ast.get(TmRef(k)) {
            Tm::Head(h) => Some(h),
            _ => None,
        })
        .collect();
    assert!(matches!(heads[..], [Head::Global(..)]), "{heads:?}");
}

/// A reading that goes on ([`Scoper::reading_on`]) lists every dotted name that it reads as a path ([`Scoper::paths`]) with no module's table at
/// hand. So a path whose module is still to be fetched hides none of the paths behind it, wherever it stands: in a term, on an
/// `unfolding` line, at the head of a pattern, on an `open` line. What is no path is not listed. The one exception here: a probe's contents are
/// left at the first refusal, as the check that elaborates leaves them.
#[test]
fn a_reading_that_goes_on_lists_every_path_with_no_table_at_hand() {
    let paths = |src: &str| -> Vec<String> {
        let stack = antt_terms::StackBudget::UNLIMITED;
        let (toks, cst) = parse_file(src, stack).expect("parses");
        let mut globals = GlobalTable::default();
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
            .named("lib.Own")
            .with_mentioned(Vec::new())
            .reading_on();
        s.file(&cst.file, &mut NamesOnly::new(FileId(0)))
            .expect("the file goes on");
        let written = |p: PathRead| match p.rooted {
            true => format!("package.{}", p.names),
            false => p.names,
        };
        // (each once, at its first reading: an `open` line that is refused is walked once more when its names are entered)
        let mut listed: Vec<String> = Vec::new();
        for path in s.paths().into_iter().map(written) {
            if !listed.contains(&path) {
                listed.push(path);
            }
        }
        listed
    };
    for (what, src, listed) in [
        (
            "a term",
            "t : lib.A.T\nt = lib.B.f lib.C.x (lib.D.g nope lib.E.y)\n",
            &["lib.A.T", "lib.B.f", "lib.C.x", "lib.D.g", "lib.E.y"][..],
        ),
        (
            "binders, a let and a where block",
            "t : (x : lib.A.T) → lib.B.U\nt = λ x. let y = lib.C.c in g lib.D.d\n  where\n    g : lib.E.V\n    g = lib.F.e\n",
            &[
                "lib.A.T", "lib.B.U", "lib.E.V", "lib.F.e", "lib.C.c", "lib.D.d",
            ],
        ),
        (
            "an unfolding line, and the body below it",
            "h : Type 1\nunfolding lib.X.DD.p lib.Y.q\nh = unfold lib.Z.r in lib.D.y\n",
            &["lib.X.DD.p", "lib.Y.q", "lib.Z.r", "lib.D.y"],
        ),
        (
            "the head of a pattern, and the clauses below it",
            "f : lib.A.T → Type 1\nf (lib.B.c x) = lib.C.g x\nf lib.B.d = lib.E.y\n",
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.y"],
        ),
        (
            "an open line, and what uses its names",
            "open lib.P.r use f\n\nt : Type 1\nt = lib.Q.g f\n",
            &["lib.P.r", "lib.Q.g"],
        ),
        (
            "a data type, a record and a mutual block",
            "data D : lib.A.T where\n  c : lib.B.U → D\n\nrecord R : Type 1 where\n  f : lib.C.V\n\nmutual\n  a : lib.E.W\n  a = b lib.F.x\n  b : Type 1\n  b = lib.G.y\n",
            &[
                "lib.A.T", "lib.B.U", "lib.C.V", "lib.E.W", "lib.F.x", "lib.G.y",
            ],
        ),
        (
            "what is refused in a pattern is a plain name",
            "f : Type 1 → Type 1\nf a__b = lib.A.x\n",
            &["lib.A.x"],
        ),
        (
            "the cases of an elim",
            "f : lib.A.T → Type 1\nf = λ x. elim x [ lib.B.c y ↦ lib.C.g y | lib.B.d ↦ lib.E.z ]\n",
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.z"],
        ),
        (
            "a mutual block with a line of its own, of which nothing is resolved",
            "unfoldable abbrev mutual\n  unfolding lib.Y.q\n  a : lib.A.T\n  a = lib.B.x\n",
            &["lib.Y.q", "lib.A.T", "lib.B.x"],
        ),
        (
            "behind the keyword",
            "t : Type 1 → Type 1\nt lib = package.lib.A.x\n",
            &["package.lib.A.x"],
        ),
        (
            "under a nearer binding of its first name a dotted name is no path",
            "data own : Type 0 where\n  c : own\n\nt : Type 1 → Type 1\nt lib = lib.f own.c\n",
            &[],
        ),
        (
            "a probe's contents, up to the first refusal, which here is that of the first path: the second is listed once the first has its table",
            "t : Type 1\nt = {! lib.A.x lib.B.y !}\n\nu : Type 1\nu = lib.C.z\n",
            &["lib.A.x", "lib.C.z"],
        ),
    ] {
        assert_eq!(paths(src), listed, "{what}:\n{src}");
    }
}

/// Over a whole file the walks over the operator index are charged a bounded number of steps per byte,
/// and there are walks besides the first and the last, but far fewer than sequences. Each text makes
/// one thing that a walk visits many or long, so a charge that is lost shows as too many walks.
#[test]
fn the_walks_over_the_operator_index_are_paid_for_by_what_is_read() {
    let n = 2_000;
    let head = "data N : Type 0 where\n  z : N\n\n";
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let declared = each(&|k| {
        format!(
            "infixl 20 ◌o{k}◌\nabbrev ◌o{k}◌ : N → N → N\n◌o{k}◌ = λ x y. x\n\nabbrev u{k} : N\nu{k} = z o{k} z\n\n"
        )
    });
    let sharing = each(&|k| format!("abbrev ◌o◌a{k}_ : N → N → N → N\n◌o◌a{k}_ = λ x y w. x\n\n"));
    let nested = each(&|k| format!("λ ◌a{k}_. z ("));
    let records = each(&|k| format!("record R{k} : Type 1 where\n  f : Type 0\n\n"));
    let group = each(&|k| format!("  g{k} : N\n  g{k} = z\n"));
    let sequences = each(&|_| "(λ ◌b◌. z) ".to_string());
    let uses = format!("abbrev f : N\nf = z {sequences}\n");
    let (long, many) = ("a".repeat(10 * n), "◌a".repeat(n / 10));
    for (what, src) in [
        ("operators declared", format!("{head}{declared}")),
        ("operators that share a part", format!("{head}{sharing}")),
        (
            "operator-named binders nested",
            format!("{head}abbrev f : N\nf = {nested}z{}\n", ")".repeat(n)),
        ),
        ("names of a block", records),
        ("members of a group", format!("{head}mutual\n{group}")),
        ("imports", format!("{head}{uses}")),
        (
            "binders with no name",
            format!(
                "{head}abbrev f : N\nf = λ {}. z {sequences}\n",
                "_ ".repeat(10 * n)
            ),
        ),
        (
            "a long name part",
            format!("{head}abbrev _{long}_ : N\n_{long}_ = z\n\n{uses}"),
        ),
        (
            "many name parts",
            format!("{head}{many}_ : N\n{many}_ = z\n\n{uses}"),
        ),
    ] {
        antt_terms::with_large_stack(move |_| {
            let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
            let mut globals = GlobalTable::default();
            let site = Site {
                file: FileId(9),
                span: crate::span::Span::at(0),
            };
            let imported = globals.push(GlobalEntry {
                name: "i".into(),
                kind: GlobalKind::Def,
                site,
            });
            let mut s = Scoper::new(
                &src,
                &toks,
                &cst,
                FileId(0),
                &mut globals,
                antt_terms::StackBudget::UNLIMITED,
            );
            for k in 0..if what == "imports" { 10 * n } else { 0 } {
                s.import(Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: format!("i{k}"),
                    global: imported,
                    fixity: None,
                    public: true,
                    unfold: true,
                });
            }
            s.file(&cst.file, &mut FakeSession { file: FileId(0) })
                .expect("scopes");
            assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
            // (Each walk except the last two is paid for by the items read after it, and an item is at
            // least a byte. A walk costs a few steps per byte of the names in scope, except the name
            // of many parts, charged its length once per part, and the imports, which are no text.)
            let unpaid = match what {
                "many name parts" => (n as u64 / 10 + 8) * (n as u64 / 40 + 8),
                "imports" => 4 * 10 * n as u64,
                _ => 4 * src.len() as u64,
            };
            let bound = OPS_CHECK_SHARE * src.len() as u64 + 2 * unpaid;
            let walks = 3..=toks.len() as u64 / 32;
            assert!(
                s.ops_walked_in_all <= bound && walks.contains(&s.ops_walks),
                "{what}: {} walks were charged {} steps, over a text of {} tokens and {} bytes",
                s.ops_walks,
                s.ops_walked_in_all,
                toks.len(),
                src.len()
            );
        });
    }
}

/// Scope a small text, whose end runs a walk. Then plant each round of `rounds` and run the check as
/// where a sequence of no items begins: nothing was read since the walk, so only the per-spelling
/// check runs. If `to_the_end`, then scope an empty file, which ends with a walk.
fn after_a_file(rounds: &[&[OpsFault]], to_the_end: bool) {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    s.file(&cst.file, &mut sess).expect("scopes");
    let walks = s.ops_walks;
    for round in rounds {
        round.iter().for_each(|what| s.plant(*what));
        s.check_ops_as_at_a_sequence(0);
        assert_eq!(
            s.ops_walks, walks,
            "nothing was read since the walk at the file's end"
        );
    }
    if to_the_end {
        s.file(&[], &mut sess).expect("scopes");
    }
}

/// What `look` panics with.
fn the_panic_of(look: impl FnOnce() + std::panic::UnwindSafe) -> String {
    let caught = std::panic::catch_unwind(look).expect_err("a panic");
    *caught.downcast::<String>().expect("a message")
}

const AT_ITS_SPELLING: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`, after `◌⊕◌⊖◌` was bound or went out of scope";
const BY_THE_LAST_WALK: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check at the end of the file";

/// Reported bindings pass the checks, whether they come, go, shadow or are shadowed.
#[test]
fn reported_operators_pass_the_checks() {
    use OpsFault::*;
    after_a_file(
        &[
            &[LocalBinds],
            &[LocalBinds, LocalBinds],
            &[LocalLeaves],
            &[BlockBinds],
            &[LocalLeaves, LocalLeaves],
        ],
        true,
    );
}

/// The per-spelling check catches an index that wrongly says the operator is bound or unbound, also
/// after the spelling has passed one check.
#[test]
fn an_operator_that_the_index_forgets_or_invents_is_caught_at_its_spelling() {
    use OpsFault::*;
    for rounds in [
        &[&[BlockBinds][..], &[IndexForgets]][..],
        &[&[IndexInvents]],
    ] {
        let words = the_panic_of(|| after_a_file(rounds, false));
        assert_eq!(words, AT_ITS_SPELLING);
    }
}

/// The per-spelling check catches an index that has the operator's innermost local in the wrong slot.
#[test]
fn an_operator_whose_local_the_index_has_in_another_slot_is_caught_at_its_spelling() {
    use OpsFault::*;
    let words = the_panic_of(|| after_a_file(&[&[LocalBinds, LocalBinds, AnotherSlot]], false));
    assert_eq!(words, AT_ITS_SPELLING);
}

/// After an event that enters the spelling into the part maps, the per-spelling check looks into each
/// list that should hold it, and the one that should not; after one that takes it out, into each again.
#[test]
fn an_operator_that_the_part_maps_have_wrong_is_caught_at_its_spelling() {
    use OpsFault::*;
    use OpsKey::*;
    for key in [FirstPart, LastPart, Role, Skeleton] {
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Unlisted(key)]], false));
        assert_eq!(words, AT_ITS_SPELLING, "bound and not listed, {key:?}");
        let words =
            the_panic_of(|| after_a_file(&[&[LocalBinds], &[LocalLeaves, Listed(key)]], false));
        assert_eq!(words, AT_ITS_SPELLING, "listed and not bound, {key:?}");
    }
    let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Listed(OtherRole)]], false));
    assert_eq!(words, AT_ITS_SPELLING);
}

/// A drift that no event reports is missed by the per-spelling check and caught by the walk at the
/// file's end: a lost binding, a list that lacks the spelling, and a list that holds it and should not.
#[test]
fn a_drift_that_no_event_tells_of_is_caught_at_the_end_of_the_file() {
    use OpsFault::*;
    for fault in [
        IndexForgetsUntold,
        Unlisted(OpsKey::LastPart),
        Listed(OpsKey::OtherRole),
    ] {
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds], &[fault]], true));
        assert_eq!(words, BY_THE_LAST_WALK);
    }
}

/// A drift that no event reports is also caught by the next walk that the items read pay for, where a
/// sequence begins.
#[test]
fn a_drift_that_no_event_tells_of_is_caught_by_the_next_walk_that_is_paid_for() {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    s.plant(OpsFault::BlockBinds);
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
        .expect("scopes");
    let walks = s.ops_walks;
    s.plant(OpsFault::IndexForgetsUntold);
    s.check_ops_as_at_a_sequence(0);
    assert_eq!(
        s.ops_walks, walks,
        "nothing was read since the walk at the file's end"
    );
    let words = the_panic_of(std::panic::AssertUnwindSafe(|| {
        s.check_ops_as_at_a_sequence(1_000)
    }));
    assert_eq!(
        words,
        "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check before an expression"
    );
}

/// A scope checker's first walk waits until the items read cover a step for each imported name: a short
/// term under many imports, such as one another front end hands in, is read without a walk.
#[test]
fn the_first_walk_waits_until_what_is_read_covers_the_imports() {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let site = Site {
        file: FileId(9),
        span: crate::span::Span::at(0),
    };
    let imported = globals.push(GlobalEntry {
        name: "i".into(),
        kind: GlobalKind::Def,
        site,
    });
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let imports = 1_000 * OPS_CHECK_SHARE as usize;
    for k in 0..imports {
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: format!("i{k}"),
            global: imported,
            fixity: None,
            public: true,
            unfold: true,
        });
    }
    s.check_ops_as_at_a_sequence(999);
    assert_eq!(s.ops_walks, 0, "too little was read");
    s.check_ops_as_at_a_sequence(1);
    assert_eq!(s.ops_walks, 1);
}

/// An operator that a layer binds and never reported is caught by a walk.
#[test]
fn an_operator_that_a_layer_does_not_report_is_caught_at_the_end_of_the_file() {
    let words = the_panic_of(|| after_a_file(&[&[OpsFault::LayerDoesNotReport]], true));
    assert_eq!(
        words,
        "antt's list of operators in scope is missing `◌⊗◌`, which is in scope; found by the full check at the end of the file"
    );
}

/// Two imports of one spelling that are not both constructors leave it ambiguous: it is no operator,
/// by the index and by the scope alike, so its name part is read as a name, which nothing binds.
#[test]
fn an_ambiguous_import_is_no_operator() {
    let src = format!("{NAT}abbrev f : ℕ → ℕ\nf x = x ⊕ x\n");
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let site = Site {
        file: FileId(9),
        span: crate::span::Span::at(0),
    };
    let two = [(); 2].map(|()| {
        globals.push(GlobalEntry {
            name: "◌⊕◌".into(),
            kind: GlobalKind::Def,
            site,
        })
    });
    let mut s = Scoper::new(
        &src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    for global in two {
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "◌⊕◌".into(),
            global,
            fixity: None,
            public: true,
            unfold: true,
        });
    }
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
        .expect("scopes");
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.finding()).collect();
    assert!(
        matches!(&errors[..], [one] if one.contains("`⊕`")),
        "{errors:?}"
    );
}

/// An operator applied resolves to the binding that its name has written plainly at the same place,
/// whichever layer binds it, and in the pairs below when one binding shadows another. Each text puts
/// `x ⊕ x` beside `◌⊕◌ x x`; an imported `◌⊕◌` is in scope in all, and only the first uses it.
#[test]
fn an_operator_applied_denotes_what_its_spelling_denotes_as_a_name() {
    use crate::span::Span;
    let both = "x ⊕ x + ◌⊕◌ x x";
    let declared = "infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ = λ a b. a\n";
    let record = "record R : Type 0 where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n";
    let in_block = format!("  infixl 7 ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n");
    for (what, text) in [
        ("an import", format!("abbrev f : ℕ → ℕ\nf x = {both}\n")),
        (
            "a block's",
            format!("{declared}abbrev f : ℕ → ℕ\nf x = {both}\n"),
        ),
        (
            "a pending member",
            format!("infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = {both}\n"),
        ),
        (
            "a module parameter",
            format!("mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
        ),
        (
            "a parameter over a block's",
            format!("{declared}mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
        ),
        (
            "a where block's over a block's",
            format!(
                "{declared}abbrev f : ℕ → ℕ\nf x = {both} where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  ◌⊕◌ = λ a b. b\n"
            ),
        ),
        (
            "a where block's pending member over a block's",
            format!(
                "{declared}abbrev f : ℕ → ℕ\nf x = x where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  zero ⊕ x = x\n  suc y ⊕ x = {both}\n"
            ),
        ),
        (
            "an opened field",
            format!(
                "{record}mod _ (M : R) where\n  open M use ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n"
            ),
        ),
    ] {
        let src = format!("{NAT}{text}");
        let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let mut globals = GlobalTable::default();
        let imported = globals.push(GlobalEntry {
            name: "◌⊕◌".into(),
            kind: GlobalKind::Def,
            site: Site {
                file: FileId(9),
                span: Span::at(0),
            },
        });
        let mut s = Scoper::new(
            &src,
            &toks,
            &cst,
            FileId(0),
            &mut globals,
            antt_terms::StackBudget::UNLIMITED,
        );
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "◌⊕◌".into(),
            global: imported,
            fixity: Some(Fixity {
                assoc: crate::cst::Assoc::Left,
                level: 7,
            }),
            public: true,
            unfold: true,
        });
        (s.file(&cst.file, &mut FakeSession { file: FileId(0) }))
            .unwrap_or_else(|e| panic!("{what}: {}", e.message.finding()));
        assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
        let res = s.finish();
        let at = src.rfind(both).expect("the two uses");
        let sites = |from: usize, len: usize| -> Vec<Site> {
            (res.iter()
                .filter(|r| r.occurrence == Span::new(from, from + len)))
            .map(|r| r.site)
            .collect()
        };
        let part = sites(at + "x ".len(), "⊕".len());
        let name = sites(at + "x ⊕ x + ".len(), "◌⊕◌".len());
        assert!(
            !part.is_empty() && part == name,
            "{what}: the part {part:?}, the name {name:?}"
        );
        assert_eq!(part[0].file == FileId(9), what == "an import", "{what}");
    }
}

/// A local comes before a pending member: inside the definition of `◌⊕◌`, a λ binder of that name is
/// what `x ⊕ x` under it means, and such a binder can have no fixity.
#[test]
fn a_local_operator_shadows_the_pending_member_of_its_name() {
    let e = scope_err(&format!(
        "{NAT}infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = (λ ◌⊕◌. (x ⊕ x)) y\n"
    ));
    assert!(
        e.contains("`◌⊕◌` is used as an operator but no fixity for it is in scope"),
        "{e}"
    );
}

/// A word that is a name and a part of an operator is refused where the text could be read either way, and only there (spec §2.4, R1).
#[test]
fn a_part_that_is_a_name_too_is_refused_where_either_could_be_meant() {
    let ite = "abbrev then : ℕ\nthen = zero\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ = λ a b c. a\n";
    let used = "abbrev t : ℕ\nt = if zero then zero else zero\n";
    let op = |name: &str| format!("infix 0 {name}\nabbrev {name} : ℕ → ℕ → ℕ\n{name} = λ a b. a\n");
    let cons = "infix 9 big◌\ninfixr 5 ◌⊕◌\ndata D : Type 0 where\n  big◌ : ℕ → D\n  big : ℕ → D\n  ◌⊕◌ : ℕ → D → D\n  ⊕ : D\nabbrev f : D → ℕ\n";
    for (text, refused) in [
        (format!("{ite}{used}"), false),
        (format!("{ite}{}{used}", op("if◌else◌")), true),
        (format!("{ite}{}{used}", op("◌else◌")), false),
        (
            format!(
                "{ite}{}infix 0 if◌\nabbrev if◌ : ℕ → ℕ\nif◌ = λ a. a\n{used}",
                op("◌else◌")
            ),
            true,
        ),
        (format!("{cons}f (big n) = n\n"), true),
        (format!("{cons}f (n ⊕ d) = n\n"), false),
        (format!("{cons}f (n ⊕ big m) = n\n"), true),
        (format!("{cons}f (zero ⊕ d) = zero\n"), true),
        // (the prelude's `tr`)
        (
            "infix 9 tr◌\nabbrev tr◌ : ℕ → ℕ\ntr◌ n = n\nabbrev t : ℕ\nt = tr zero\n".to_string(),
            false,
        ),
    ] {
        let said = scope(&format!("{NAT}{text}")).err();
        let so = (said.as_ref()).is_some_and(|e| e.contains("is both a name and a part"));
        assert_eq!((said.is_some(), so), (refused, refused), "{text}{said:?}");
    }
}

/// A Σ binder that is named like an operator binds the operator behind it, as it binds the plain name. Before it the declared one is meant.
#[test]
fn a_sigma_binder_rebinds_an_operator_applied_behind_it() {
    use crate::span::Span;
    let declared = "abbrev ⌈◌⌉ : ℕ → ℕ\n⌈◌⌉ = λ a. a\n";
    let src = format!(
        "{NAT}{declared}abbrev T : ℕ → Type 0\nT x = ⌈ x ⌉ × (⌈◌⌉ : ℕ → ℕ) × ⌈ x ⌉ + ⌈◌⌉ x\n"
    );
    let (_, res, _) = scope(&src).unwrap();
    let site_of = |from: usize, len: usize| -> Vec<usize> {
        (res.iter()
            .filter(|r| r.occurrence == Span::new(from, from + len)))
        .map(|r| r.site.span.start as usize)
        .collect()
    };
    let binder = src.rfind("(⌈◌⌉ :").expect("the binder") + 1;
    let signature = src.find(" ⌈◌⌉ :").expect("the declaration") + 1;
    let before = src.rfind("⌈ x ⌉ ×").expect("the use before the binder");
    let behind = src.rfind("⌈ x ⌉ +").expect("the use behind it");
    let plain = src.rfind("⌈◌⌉ x").expect("the plain name");
    assert_eq!(site_of(before, "⌈".len()), [signature]);
    assert_eq!(site_of(behind, "⌈".len()), [binder]);
    assert_eq!(site_of(plain, "⌈◌⌉".len()), [binder]);
}

/// A module's exports are in the order of their spellings however they are given, those of one
/// spelling as they were given; and `named` finds all of a spelling and nothing else: also the first
/// and the last, a spelling that is a prefix of another, and none.
#[test]
fn exports_are_found_by_their_spelling_however_they_were_given() {
    let import = |(spelling, id): &(&str, u32)| Import {
        own: Default::default(),
        passes: Default::default(),
        spelling: spelling.to_string(),
        global: GlobalId(*id),
        fixity: None,
        public: true,
        unfold: true,
    };
    let given = [
        ("m", 4),
        ("a", 9),
        ("z", 0),
        ("mm", 2),
        ("m", 1),
        ("b", 7),
        ("m", 3),
    ];
    let mut set = Exports::new(given[..5].iter().map(import).collect());
    given[5..].iter().for_each(|i| set.insert(import(i)));
    let all: Vec<(&str, u32)> = (set.iter().map(|i| (i.spelling.as_str(), i.global.0))).collect();
    let in_order = [
        ("a", 9),
        ("b", 7),
        ("m", 4),
        ("m", 1),
        ("m", 3),
        ("mm", 2),
        ("z", 0),
    ];
    assert_eq!(all, in_order);
    for spelling in ["a", "b", "m", "mm", "z", "", "l", "n", "zz"] {
        let found: Vec<u32> = set.named(spelling).iter().map(|i| i.global.0).collect();
        let filtered: Vec<u32> = (in_order.iter().filter(|(s, _)| *s == spelling))
            .map(|(_, id)| *id)
            .collect();
        assert_eq!(found, filtered, "{spelling}");
    }
}

/// Written escaped, a name is declared, bound and used whatever it spells (§2.1): a reserved word, the
/// start of a comment, a name with a part that is none. It is the name it spells: the bare spelling, where the
/// lexer reads that as a name, means the same.
#[test]
fn an_escaped_name_is_declared_bound_and_used() {
    for name in ["in", "λ", "--x", "count_0", "kind_held_as", "a__b", "open_"] {
        let n = format!("«{name}»");
        // (the forms of the test below, which refuses the last four written bare)
        for src in [
            format!(
                "abbrev pub {n} : Type 1\n{n} = Type 0\nabbrev pub «use» : Type 1\n«use» = {n}\n"
            ),
            format!("pub data {n} : Type 0 where\nabbrev pub «use» : Type 1\n«use» = {n} → {n}\n"),
            format!("pub data D : Type 0 where\n  {n} : D\nabbrev pub «use» : D\n«use» = {n}\n"),
            format!("record {n} : Type 0 where\n"),
            format!(
                "pub record R : Type 1 where\n  pub {n} : Type 0\nabbrev pub «use» : R → Type 0\n«use» r = r.{n}\n"
            ),
            format!("abbrev f : Type 1\nf = {n} where\n  {n} : Type 1\n  {n} = Type 0\n"),
            format!("abbrev f {{{n}}} : Type ({n} + 1)\nf = Type {n}\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {n}. {n}\n"),
            format!("abbrev f : ({n} : Type 0) → {n} → {n}\nf a b = b\n"),
            format!("abbrev f : Type 1\nf = let {n} = Type 0 in {n}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {n} = {n}\n"),
            format!("data D ({n} : Type 0) : Type 0 where\n  c : {n} → D {n}\n"),
            format!("mod _ ({n} : Type 0) where\n  abbrev f : Type 0\n  f = {n}\n"),
            format!(
                "abbrev f : {{{n} : Type 0}} → {n} → {n}\nf x = x\nabbrev g : Type 0 → Type 0\ng A = f {{{n} = Type 0}} A\n"
            ),
        ] {
            assert_eq!(scope_errs(&src), [""; 0], "{src}");
        }
    }
    // one atom, two ways to write it
    // (a bare word with a hole that is no operator's name is read as the atom of its characters)
    for (declared, used) in [("count_0", "count_0"), ("«x»", "x"), ("x", "«x»")] {
        let src = format!(
            "abbrev pub {declared} : Type 1\n{declared} = Type 0\nabbrev pub «use» : Type 1\n«use» = {used}\n"
        );
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
    }
    assert!(
        scope_err("abbrev «x» : Type 1\n«x» = Type 0\nabbrev x : Type 1\nx = Type 0\n")
            .contains("already declared")
    );
}

/// A name is a sequence of atoms and holes, and `« »` makes one atom of what stands inside.
#[test]
fn an_escape_makes_one_atom() {
    let n = "data N : Type 0 where\n  z : N\n";
    // `max_len` is one atom. It has no parts, so the words `max` and `len` stay free, under every kind of binder and under a declaration.
    // The control: `max◌len`, two atoms around a hole, takes them.
    let taken = "`max` is a name part of an operator in scope and cannot be bound here; rename it";
    for text in [
        "abbrev f : N → N → N\nf = λ B. λ max. max\n",
        "abbrev f : N → N → N\nf B max = max\n",
        "abbrev f : (B : N) → (max : N) → N\nf a b = b\n",
        "abbrev f : {B : N} → {max : N} → N\nf = z\n",
        "abbrev f : N\nf = let B = z in let max = z in max\n",
        "abbrev f : Type 0\nf = (B : N) × (max : N) × N\n",
        "data D (B : N) (max : N) : Type 0 where\n",
        "record R (B : N) (max : N) : Type 0 where\n",
        "mod _ (B : N) (max : N) where\n  abbrev f : N\n  f = max\n",
        "abbrev B : N → N\nB = λ a. a\nabbrev f : N → N\nf = λ max. max\n",
    ] {
        let with = |binder: &str| format!("{n}{}", text.replace('B', binder));
        assert_eq!(scope_errs(&with("max_len")), [""; 0], "{text}");
        assert_eq!(scope_errs(&with("max◌len")), [taken], "{text}");
    }
    // It is another name than `max◌len`: each is written as it was bound, and both can be declared.
    let used = |binder: &str, body: &str| format!("{n}abbrev f : N → N\nf = λ {binder}. {body}\n");
    assert_eq!(scope_errs(&used("max_len", "max_len")), [""; 0]);
    assert_eq!(scope_errs(&used("max◌len", "max◌len")), [""; 0]);
    // (what each is then asked: `a_name_that_is_not_in_scope_is_asked_whether_a_near_one_was_meant`)
    assert_eq!(
        scope_errs(&used("max_len", "max◌len")),
        ["`max◌len` is not in scope"]
    );
    assert_eq!(
        scope_errs(&used("max◌len", "max_len")),
        ["`max_len` is not in scope"]
    );
    let both = format!("{n}abbrev a_b : N\na_b = z\nabbrev a◌b : N → N\na◌b x = x\n");
    assert_eq!(scope_errs(&both), [""; 0]);
    // `a + b` is `◌+◌ a b`, and is not `_+_ a b`.
    let plus = format!("{n}infixl 6 ◌+◌\nabbrev ◌+◌ : N → N → N\na + b = a\n");
    let under = |body: &str| format!("{plus}abbrev u : N\nu = {body}\n");
    assert_eq!(scope_errs(&under("◌+◌ z z")), [""; 0]);
    let old = "is not in scope: an operator's argument places are written `◌`, as in";
    assert_eq!(
        scope_errs(&under("_+_ z z")),
        [format!("`_+_` {old} `◌+◌`")]
    );
    assert_eq!(scope_errs(&under("(_+ z) z")), [format!("`_+` {old} `◌+`")]);
    assert_eq!(
        scope_errs(&under("(λ _⊕_. z ⊕ z) z")),
        [format!("`⊕` {old} `◌⊕◌`")]
    );
    assert_eq!(
        scope_errs(&under("(λ max_len_. len) z")),
        ["`len` is not in scope"]
    );
    let list = format!("{n}data L : Type 0 where\n  _::_ : N → L → L\nabbrev u : L → N\n");
    for pattern in ["x :: xs", "_ :: xs", "x :: y :: xs"] {
        let said = scope_errs(&format!("{list}u ({pattern}) = z\n"));
        assert_eq!(said, [format!("`::` {old} `◌::◌`")], "{pattern}");
    }
    for (sides, why) in [
        (":: (one x)", "no constructor `one`"),
        (":: x x", "bound twice"),
    ] {
        let said = scope_err(&format!("{list}u {sides} = z\n"));
        assert!(said.contains(why), "{said}");
    }
    let field = format!("{n}record M : Type 0 where\n  _·_ : N → N → Type 0\n  law : z · z\n");
    assert_eq!(scope_errs(&field), [format!("`·` {old} `◌·◌`")]);
    let clause = scope_err(&format!("{n}abbrev _⊕_ : N → N → N\na ⊕ b = a\n"));
    assert!(clause.contains("written `◌`: `◌⊕◌`"), "{clause}");
    assert_eq!(scope_errs(&under("(λ _+_. z + z) z")), [""; 0]);
    assert_eq!(scope_errs(&under("(λ _+. _+) z")), [""; 0]);
    // An atom is a part of an operator's name like any other: `◌_+_◌ a b` and `a _+_ b` are one thing.
    let odd = format!("{n}infixl 6 ◌_+_◌\nabbrev ◌_+_◌ : N → N → N\na _+_ b = a\n");
    for body in ["z _+_ z", "◌_+_◌ z z", "z _+_ z _+_ z", "(◌_+_ z) z"] {
        let src = format!("{odd}abbrev u : N\nu = {body}\n");
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
    }
    assert_eq!(
        scope_errs(&format!("{odd}abbrev u : N → N\nu = λ _+_. z\n")),
        ["`_+_` is a name part of an operator in scope and cannot be bound here; rename it"]
    );
    // Not a reserved word: its marks are dropped, as of any atom, and `◌in◌` is no operator's name.
    assert!(
        scope_err(&format!("{n}abbrev ◌«in»◌ : N → N → N\n◌«in»◌ a b = a\n"))
            .contains("has the part `in`, which is a reserved word")
    );
    // The marks are a way of writing: `«+»` and `+` are one atom, as a part, in the operator's name and at a binder.
    assert_eq!(scope_errs(&under("z «+» z")), [""; 0]);
    assert_eq!(scope_errs(&under("◌«+»◌ z z")), [""; 0]);
    assert!(
        scope_err(&format!("{plus}abbrev u : N → N\nu = λ «+». z\n"))
            .contains("is a name part of an operator in scope")
    );
    // A name that is spelled like a part and was declared before the operator is written in parentheses, and the refusal says so.
    let hidden = |used: &str| {
        format!("abbrev + : Type 1\n+ = Type 0\n{plus}abbrev u : Type 1\nu = {used}\n")
    };
    let hint = "an operand is missing before `+` (here `+` is read as part of an operator; to use the name `+` that is in scope, write `(+)`)";
    assert_eq!(scope_errs(&hidden("(+)")), [""; 0]);
    assert_eq!(scope_errs(&hidden("+")), [hint]);
    assert_eq!(scope_errs(&hidden("«+»")), [hint]);
    let at_the_end = hint.replace("before `+`", "at the end");
    assert_eq!(scope_errs(&hidden("z +")), [at_the_end]);
    // (likewise a name that an `open` line gave)
    let opened = |used: &str| {
        format!(
            "{plus}record R : Type 0 where\n  one : N\nmod _ (r : R) where\n  open r use one as +\n  abbrev u : N\n  u = {used}\n"
        )
    };
    assert_eq!(scope_errs(&opened("+")), [hint]);
    assert_eq!(scope_errs(&opened("(+)")), [""; 0]);
    // (nothing else in scope has that spelling: no note)
    assert_eq!(
        scope_errs(&under("+")),
        ["an operand is missing before `+`"]
    );
    // An atom that is written bare is a name, in a name with an escape too.
    for (name, why) in [
        ("«x»◌0", "has the part `0`, which is a numeral"),
        ("«x»◌in", "has the part `in`, which is a reserved word"),
    ] {
        let e = scope_err(&format!("abbrev {name} : Type 1\n{name} = Type 0\n"));
        assert!(e.contains(why), "{name}: {e}");
    }
    // A module's name has no hole.
    let report = crate::session::check_file(
        "use Prim.Axiom as ◌+◌\n",
        antt_terms::StackBudget::UNLIMITED,
    );
    let said = report.stopped.expect("it is refused");
    assert!(said.words().contains("cannot stand in a module's name"));
    // A fixity line names an operator, and an atom is none.
    assert!(
        scope_err(&format!("{n}infixl 6 _+_\nabbrev _+_ : N\n_+_ = z\n"))
            .contains("is not an operator name")
    );
}

/// In a name antt's own text declares or binds, each part between `_` places is itself a name. The
/// refusal is the scope checker's, at the part, for the declaration it stands in; the file goes on.
#[test]
fn every_part_of_a_declared_or_bound_name_is_itself_a_name() {
    const RULE: &str = "in a name `◌` marks an argument place and each part between those places \
                        must itself be a name";
    let e = scope_err("abbrev ◌do◌ : Type 0 → Type 0 → Type 0\n◌do◌ a b = a\n");
    assert_eq!(
        e,
        format!(
            "10: the name `◌do◌` has the part `do`, which is a reserved word (it opens a `do` block); \
             {RULE}: rename it"
        )
    );
    // the place is the part's, in bytes, also after multi-byte characters
    assert!(scope_err("abbrev ∷∷◌do : Type 1\n∷∷◌do = Type 0\n").starts_with("16: "));
    for (name, part, what) in [
        ("◌↦◌", "↦", "a reserved word"),
        ("[◌]", "[", "a reserved word"),
        ("◌≃[◌]◌", "]", "a reserved word"),
        ("open◌", "open", "a reserved word"),
        ("x◌1", "1", "a numeral"),
        ("◌?a◌", "?a", "a hole"),
        ("and◌elim◌left", "elim", "a reserved word"),
    ] {
        let refusal = format!("the name `{name}` has the part `{part}`, which is {what}; {RULE}: ");
        // every place that declares or binds: a function, a data type, a constructor, a record, a
        // field, a `where` function, a level parameter; a λ's, a Π's, a `let`'s and a pattern's
        // variable, a data and a module parameter
        for src in [
            format!("abbrev {name} : Type 1\n{name} = Type 0\n"),
            format!("data {name} : Type 0 where\n"),
            format!("data D : Type 0 where\n  {name} : D\n"),
            format!("record {name} : Type 0 where\n"),
            format!("record R : Type 1 where\n  {name} : Type 0\n"),
            format!("abbrev f : Type 1\nf = g where\n  {name} : Type 1\n  {name} = Type 0\n"),
            format!("abbrev f {{{name}}} : Type 1\nf = Type 0\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {name}. {name}\n"),
            format!("abbrev f : ({name} : Type 0) → Type 0\nf a = a\n"),
            format!("abbrev f : Type 1\nf = let {name} = Type 0 in {name}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {name} = {name}\n"),
            format!("data D ({name} : Type 0) : Type 0 where\n"),
            format!("mod _ ({name} : Type 0) where\n  abbrev f : Type 1\n  f = Type 0\n"),
        ] {
            let errs = scope_errs(&src);
            assert!(
                errs.first().is_some_and(|e| e.starts_with(&refusal)),
                "{src}\n{errs:?}"
            );
        }
    }
    // one declaration is refused, not the file: what stands below is read
    let errs = scope_errs("abbrev h◌1 : Type 1\nh◌1 = Type 0\nabbrev ok : Type 1\nok = nope\n");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(errs[1].contains("`nope` is not in scope"), "{errs:?}");
    // a use of such a name that nothing declares is not in scope, like any other
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = count◌0\n"),
        ["`count◌0` is not in scope"]
    );
    // punctuation glued to a placeholder is more often a missing space
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = _]\n"),
        [
            "`_]` is not in scope: it was read as one name; to write `]` itself beside a `_`, put a space between them"
        ]
    );
    // but beside a word it is part of a name
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = ×_prop\n"),
        ["`×_prop` is not in scope"]
    );
    // a name that is no constructor, applied in a pattern
    let data = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev d : N → N\nd n = n\n\n";
    for (clause, why) in [
        ("f (succ m) = z", "no constructor `succ` is in scope"),
        (
            "f (d m) = z",
            "`d` is not a constructor, nor declared `pattern abbrev`",
        ),
        (
            "f n = elim n [ z ↦ z | succ m ↦ z ]",
            "no constructor `succ` is in scope",
        ),
        (
            "f n = elim n [ z ↦ z | d m ↦ z ]",
            "`d` is not a constructor, nor declared `pattern abbrev`",
        ),
    ] {
        let (head, more) = match why.contains("succ") {
            true => ("succ", ""),
            false => ("d", "; a constructor that it hides is written `T.c`"),
        };
        assert_eq!(
            scope_errs(&format!("{data}abbrev f : N → N\n{clause}\n")),
            [format!(
                "`{head}` is applied to arguments in a pattern, but {why} (a pattern is made of constructors, variables and `_`){more}"
            )],
            "{clause}"
        );
    }
    // (an operator nothing is known of: the head is what the refusal speaks of)
    assert_eq!(
        scope_errs(&format!("{data}abbrev f : N → N\nf (x ∷ xs) = z\n")),
        [
            "`x` is applied to arguments in a pattern, but no constructor `x` is in scope (a pattern is made of constructors, variables and `_`)"
        ]
    );
    // an operator in scope run together with names in scope: what to write
    let run_together = |body: &str| {
        scope_errs(&format!(
            "infixl 6 ◌+◌\nabbrev ◌+◌ : Type 0 → Type 0 → Type 0\n◌+◌ a b = a\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
        ))
        .join(" / ")
    };
    for (body, name, write) in [
        ("n+n", "n+n", "n + n"),
        ("n +n", "+n", "+ n"),
        ("n+ n", "n+", "n +"),
    ] {
        assert_eq!(
            run_together(body),
            format!(
                "`{name}` is not in scope: it was read as one name; if the `+` in it belongs to the operator in scope, write `{write}`"
            )
        );
    }
    assert!(
        run_together("n+n+1")
            .ends_with("if the signs in it are the operators in scope, write `n + n + 1`")
    );
    // (a near name is advised instead)
    let near = run_together("let n+n+0 = n in n+n+1");
    assert_eq!(near, "`n+n+1` is not in scope");
    assert_eq!(run_together("n++n"), "`n++n` is not in scope");
    // (a dash between two declared names is a lemma's name; beside a variable it may be the operator)
    let dashed = |body: &str| {
        scope_errs(&format!(
            "infixl 6 ◌-◌\nabbrev ◌-◌ : Type 0 → Type 0 → Type 0\n◌-◌ a b = a\n\nabbrev one : Type 1\none = Type 0\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
        ))
        .join(" / ")
    };
    assert_eq!(dashed("one-one"), "`one-one` is not in scope");
    assert!(!dashed("f-one").contains("f - one"));
    assert!(dashed("n-one").ends_with("write `n - one`"));
    // the core text format's notation for an abstraction over dimensions, pasted into a source file: what to write
    assert_eq!(
        run_together("⟨i⟩ n"),
        "`⟨i⟩` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes an abstraction over dimensions; in a source file they are `λ i. t` and `λ i j. t`"
    );
    assert!(
        run_together("⟨i j⟩ n").starts_with(
            "`⟨i` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes"
        ),
        "{}",
        run_together("⟨i j⟩ n")
    );
    // (an operator in scope that begins so comes first)
    assert_eq!(
        scope_errs("infix 4 ⟨◌⟩◌\nabbrev ⟨◌⟩◌ : Type 0 → Type 0 → Type 0\n⟨ a ⟩ b = a\n\nabbrev f : Type 0 → Type 0\nf n = ⟨n ⟩ n\n")
            .join(" / "),
        "`⟨n` is not in scope: it was read as one name; if the `⟨` in it belongs to the operator in scope, write `⟨ n`"
    );
    // the printer's name for a `where`-bound function, pasted back from a goal
    let lifted = |body: &str| {
        let src = format!(
            "abbrev f : Type 0 → Type 0\nf n = go n where\n  go : Type 0 → Type 0\n  go m = m\n\nabbrev g : Type 0 → Type 0\ng n = {body}\n"
        );
        let report = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let errors = (report.decls.iter().flat_map(|d| d.errors.iter())).chain(&report.stopped);
        errors.map(|e| e.words()).collect::<Vec<_>>().join(" / ")
    };
    let said = lifted("f.@where.go.@where.h n");
    assert!(
        said.starts_with("a name such as `f.@where.g` is how antt shows `g` of the `where` block"),
        "{said}"
    );
    // (`where` behind a dot is a name like `in`)
    assert_eq!(
        lifted("n.where.go").replace("where", "in"),
        lifted("n.in.go")
    );
    // (not where what stands beside the operator is itself unknown)
    assert_eq!(run_together("n+m"), "`n+m` is not in scope");
    assert_eq!(run_together("add-comm"), "`add-comm` is not in scope");
    // a file that does not parse never reaches the scope checker: the syntax error names the
    // nearest such name before it, a likely cause, in the refusal's words
    for (src, at, name) in [
        ("k = λ_. zero\n", "1:5", "`λ_` is one name"),
        (
            "k n = elim n [ z ↦ z | s m ↦ _]\nj = z\n",
            "1:30",
            "`_]` is one name",
        ),
        (
            "k n = elim n [ z ↦ z | s m ↦ _]\n",
            "1:30",
            "`_]` is one name",
        ),
        (
            "infixr 2 ◌↦◌\n◌↦◌ : Type 0 → Type 0 → Type 0\nA ↦ B = A\n",
            "2:1",
            "the name `◌↦◌` has the part",
        ),
    ] {
        let e = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect_err("does not parse");
        assert!(
            e.message
                .finding()
                .contains(&format!(" (note: at {at}, {name}")),
            "{src}\n{}",
            e.message.finding()
        );
    }
    let e = parse_file("k = λ. zero\n", antt_terms::StackBudget::UNLIMITED).expect_err("no parse");
    assert!(
        !e.message.finding().contains("has the part"),
        "{}",
        e.message.finding()
    );
    // a fixity line (an import's bare names: tests/modules.rs)
    assert!(scope_err("infixl 5 ◌0◌\n").contains("has the part `0`, which is a numeral"));
    // the refused name is no operator, so its parts stay ordinary words: one error
    let errs = scope_errs(&format!(
        "{NAT}abbrev h◌1 : ℕ\nh◌1 = zero\nabbrev k : ℕ → ℕ\nk h = suc h\n"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
}

/// A signature's level parameters are in scope in its clauses; writing one again on the left of
/// `=` is refused, and the refusal says that they need not be written there.
#[test]
fn a_level_parameter_repeated_on_a_clauses_left_is_told_it_is_in_scope_already() {
    let errs = scope_errs(&format!(
        "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL {{ℓ}} x = x\n"
    ));
    assert_eq!(
        errs,
        vec![
            "`ℓ` is a level parameter here, in scope already: nothing binds it again (a clause does not repeat its signature's level parameters on the left of `=`), and a term variable needs another name"
                .to_string()
        ]
    );
    // (in scope in the clause's body, with nothing written on the left)
    assert!(
        scope_errs(&format!(
            "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL x = x\nabbrev useL {{ℓ}} : {{A : Type ℓ}} → A → A\nuseL x = idL {{ℓ}} x\n"
        ))
        .is_empty()
    );
}

/// A name that the signature binds and the clause does not: the message says that a signature's names do not
/// reach the clauses, and what to write.
#[test]
fn a_name_the_signature_binds_is_said_to_be_that() {
    let braces = "`A` is not in scope: `idw`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, `idw {A = A} … = …`";
    // in a `where` helper's signature, and in the body
    for text in [
        "abbrev idw {ℓ} : {A : Type ℓ} → A → A\nidw a = go a\n  where\n    go : A → A\n    go x = x\n",
        "abbrev idw {ℓ} : {A : Type ℓ} → A → Type ℓ\nidw a = A\n",
    ] {
        assert_eq!(scope_errs(text), [braces], "{text}");
    }
    // an explicit argument; one behind an arrow; the nearest function's signature is the one named
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev ex : ℕ → (n : ℕ) → ℕ\nex k m = n\n")),
        [
            "`n` is not in scope: `ex`'s signature binds it, but a signature's names do not reach the clauses; use what the left of the clause writes for that argument"
        ]
    );
    // an implicit behind an explicit argument is bound at its place (before it, it is refused later)
    for signature in [
        "(n : ℕ) → {B : Type 0} → B → Type 0",
        "ℕ → {B : Type 0} → B → Type 0",
    ] {
        assert_eq!(
            scope_errs(&format!("{NAT}abbrev ar : {signature}\nar n b = B\n")),
            [
                "`B` is not in scope: `ar`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, at its place among the arguments, `ar … {B = B} … = …`"
            ]
        );
        assert!(
            scope_errs(&format!(
                "{NAT}abbrev ar : {signature}\nar n {{B = B}} b = B\n"
            ))
            .is_empty()
        );
    }
    // of two binders of one name the later, which shadows the other
    let twice = scope_errs(&format!(
        "{NAT}abbrev tw : (A : ℕ) → {{A : Type 0}} → A → Type 0\ntw n a = A\n"
    ));
    assert!(twice[0].ends_with("`tw … {A = A} … = …`"), "{twice:?}");
    // an operator is shown by its whole name, as its clause then has to be written
    let operator = "infixl 6 ◌⊕◌\nabbrev ◌⊕◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n";
    let between = scope_errs(&format!("{operator}a ⊕ b = A\n"));
    assert!(between[0].ends_with("`◌⊕◌ {A = A} … = …`"), "{between:?}");
    assert!(scope_errs(&format!("{operator}◌⊕◌ {{A = A}} a b = A\n")).is_empty());
    let nested = scope_errs(&format!(
        "{NAT}abbrev out : (n : ℕ) → ℕ\nout k = go k\n  where\n    go : (n : ℕ) → ℕ\n    go m = n\n"
    ));
    assert!(
        nested[0].starts_with("`n` is not in scope: `go`'s signature binds it"),
        "{nested:?}"
    );
    // bound on the left it is in scope; another name keeps the plain message; so does a name that only
    // a binder further in binds
    assert!(
        scope_errs("abbrev ok {ℓ} : {A : Type ℓ} → A → A\nok {A = A} a = go a\n  where\n    go : A → A\n    go x = x\n")
            .is_empty()
    );
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev no : (n : ℕ) → ℕ\nno k = zzz\n")),
        ["`zzz` is not in scope"]
    );
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev in' : ((n : ℕ) → ℕ) → ℕ\nin' f = n\n")),
        ["`n` is not in scope"]
    );
    // after the function's clauses its signature is forgotten
    assert_eq!(
        scope_errs(&format!(
            "{NAT}abbrev one : (n : ℕ) → ℕ\none k = k\nabbrev two : ℕ\ntwo = n\n"
        )),
        ["`n` is not in scope"]
    );
}

#[test]
fn a_where_helper_naming_its_own_function_says_why_it_is_out_of_scope() {
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tF n)\n"
    ));
    assert!(
        errs[0].starts_with("`tF` is not in scope inside its own `where` block: a `where`-bound function is lifted out of the clause as a definition of its own over the clause's variables, so it cannot use `tF`"),
        "{errs:?}"
    );
    // an operator used infix in its own where block is named by the operator; a nested where
    // block still names the outer function; any other unbound name there keeps the plain message
    let errs = scope_errs(&format!(
        "{NAT}infixl 6 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ m = m\nsuc n ⊕ m = h zero\n  where\n    h : ℕ → ℕ\n    h k = suc (n ⊕ k)\n"
    ));
    assert!(
        errs[0].starts_with(
            "`⊕` is a name part of `◌⊕◌`, which is not in scope inside its own `where` block"
        ),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = k m\n      where\n        k : ℕ → ℕ\n        k j = suc (tF n)\n"
    ));
    assert!(
        errs[0].starts_with("`tF` is not in scope inside its own `where` block"),
        "{errs:?}"
    );
    // the other functions of a `mutual` block are hidden with it
    let errs = scope_errs(&format!(
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = h zero\n    where\n      h : ℕ → ℕ\n      h m = sF f\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
    ));
    assert!(
        errs[0].starts_with(
            "`sF` is not in scope inside a `where` block of a function of its `mutual` block"
        ),
        "{errs:?}"
    );
    // … and, hidden, are members all the same: a helper does not take the name of one
    let errs = scope_errs(&format!(
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = sF f\n    where\n      sF : F → ℕ\n      sF x = zero\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
    ));
    assert!(
        errs[0].starts_with("`sF` is already a member of the group being defined"),
        "{errs:?}"
    );
    // … nor, however deep, the name of a function it stands under
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = go n\n  where\n    go : ℕ → ℕ\n    go x = f x\n      where\n        f : ℕ → ℕ\n        f y = y\n"
    ));
    assert!(
        errs[0].starts_with("`f` is a function this `where` block stands under"),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tG n)\n"
    ));
    assert_eq!(errs[0], "`tG` is not in scope", "{errs:?}");
}

#[test]
fn a_clause_apart_from_its_signature_is_named_at_both_ends() {
    // `f`'s signature, then `g`'s whole declaration, then `f`'s clause: `f`'s error says where
    // its clauses went and `g`'s says whose clause it took in (the stray clause is grouped with
    // `g`, so `g` is rejected too)
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nf x = g (g x)\n"
    ));
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(
        errs[0].starts_with("`f`'s clauses stand apart from this signature, after `g`'s declaration: a definition's clauses go directly below its signature — move those declarations above it"),
        "{}",
        errs[0]
    );
    assert!(
        errs[1].starts_with("this is a clause of `f`, standing among `g`'s"),
        "{}",
        errs[1]
    );
    // an operator-form clause taken in by `g`'s group: the resolved head is named
    let errs = scope_errs(&format!(
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nx ⊛ y = y\n"
    ));
    assert!(
        errs[1].starts_with("this is a clause of `◌⊛◌`, standing among `g`'s"),
        "{errs:?}"
    );
    // operator form at both ends, and a data declaration in between (no group takes the clause in)
    let errs = scope_errs(&format!(
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\ndata D : Type 0 where\n  d : D\nx ⊛ y = y\n"
    ));
    assert!(
        errs[0].starts_with(
            "`◌⊛◌`'s clauses stand apart from this signature, after `D`'s declaration"
        ),
        "{errs:?}"
    );
    assert!(
        errs[1].starts_with("this is a clause of `◌⊛◌`, whose signature stands further up"),
        "{errs:?}"
    );
    // the function's own name stands first and the side reads as another operator's application: it may be that operator's clause, or
    // one of its name parts was meant as a variable. The refusal says both
    const IF_A_VARIABLE: &str = " was meant as a variable, rename it: a name part of ";
    for (clause, part) in [
        ("u ! = zero", "`!`"),
        ("u x ! = x", "`!`"),
        ("u ! + x = x", "`+`"),
    ] {
        let errs = scope_errs(&format!(
            "{NAT}infixl 20 ◌!\nabbrev ◌! : ℕ → ℕ\nn ! = n\nabbrev u : ℕ → ℕ → ℕ\n{clause}\n"
        ));
        let operator = if part == "`+`" { "`◌+◌`" } else { "`◌!`" };
        assert!(
            errs.iter().any(|e| {
                e.starts_with(&format!(
                    "this is a clause of {operator}, standing among `u`'s"
                )) && e.ends_with(&format!(
                    ". If {part}{IF_A_VARIABLE}{operator} cannot be bound here"
                ))
            }),
            "{clause}: {errs:?}"
        );
    }
    // (an operator that is no finished definition of the file: a sibling of a `mutual` block)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌!\nmutual\n  ◌! : ℕ → ℕ\n  n ! = n\n  u : ℕ → ℕ → ℕ\n  u ! = zero\n"
    ));
    assert!(
        errs.iter().any(|e| {
            e.starts_with("this clause follows the signature of `u` but does not define it")
                && e.ends_with(&format!(
                    ": the left side reads as an operator's application. If `!`{IF_A_VARIABLE}an operator in scope cannot be bound here"
                ))
        }),
        "{errs:?}"
    );
    // (each part of a mixfix operator is named)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌⁇◌‼\nabbrev ◌⁇◌‼ : ℕ → ℕ → ℕ\nn ⁇ m ‼ = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ = x\n"
    ));
    assert!(
        errs.iter()
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼`"))),
        "{errs:?}"
    );
    // (and each spelling once)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌⁇◌‼◌⁇◌\nabbrev ◌⁇◌‼◌⁇◌ : ℕ → ℕ → ℕ → ℕ → ℕ\nn ⁇ m ‼ k ⁇ l = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ y ⁇ z = x\n"
    ));
    assert!(
        errs.iter()
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼◌⁇◌`"))),
        "{errs:?}"
    );
    // where the part that is read is the function's own name, no variable is in question
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 u◌\nabbrev u◌ : ℕ → ℕ\nu n = n\nabbrev u : ℕ → ℕ\nu x = x\n"
    ));
    assert!(
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        "{errs:?}"
    );
    // nor is the sentence added where the operator is a constructor: most often such a side is a pattern that lacks its parentheses
    let errs = scope_errs(&format!(
        "{NAT}{LIST}abbrev len : List ℕ → ℕ\nlen x ∷ xs = zero\n"
    ));
    assert!(
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        "{errs:?}"
    );
    // with nothing of `f`'s further down, the plain message stands — also when a later operator's
    // clause merely uses `f` as a pattern variable, and when a second signature of `f` follows
    assert!(
        scope_err(&format!("{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ\ng = zero\n"))
            .contains("`f` is declared but not defined")
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ\ninfixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nf ⊛ y = y\n"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(
        errs[0].contains("`f` is declared but not defined"),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ\nabbrev g : ℕ\ng = zero\nabbrev f : ℕ\nf = zero\n"
    ));
    assert!(
        errs[0].contains("`f` is declared but not defined"),
        "{errs:?}"
    );
    // a first item that is a constructor names no function: the plain message
    let errs = scope_errs(&format!("{NAT}abbrev g : ℕ → ℕ\ng x = suc x\nzero y = y\n"));
    assert!(
        errs[0].contains("this clause follows the signature of `g` but does not define it"),
        "{errs:?}"
    );
}

/// For every use of a local in `src`'s groups, the span of the node that holds it and its de
/// Bruijn index, counted by the cache key's walk (`incr/key.rs`). A use holds its binder's id and
/// no index; these tests' hand-written `#k` say which binder each variable must resolve to, and go
/// on saying it. They now check the walk's count too (with the ten pinned keys of
/// `tests/entry.rs`): a string passes only if the scope checker chose the right binder and the
/// walk has the right binders in force, in the right order, between the use and it.
pub(super) fn indices_of(src: &str) -> crate::hash::Map<(u32, u32, u32), u32> {
    let Ok((groups, _, g)) = scope(src) else {
        return Default::default();
    };
    indices_of_groups(src, &groups, &g)
}

/// [`indices_of`] for groups already scoped (a text that needs imports to scope), whose tokens are [`LAST_SCOPED`].
fn indices_of_groups(
    src: &str,
    groups: &[Scoped],
    g: &GlobalTable,
) -> crate::hash::Map<(u32, u32, u32), u32> {
    let toks = LAST_SCOPED.take().expect("a text was scoped");
    let name_of = |id: GlobalId| -> std::sync::Arc<str> { g.get(id).name.as_str().into() };
    let mut out = crate::hash::Map::new();
    for gr in groups {
        for (at, id, k) in crate::incr::key::GroupKey::indices(Toks::new(src, &toks), &name_of, gr)
        {
            if let Some(old) =
                out.insert((at.start, at.end, id.place().expect("a written binder")), k)
            {
                assert_eq!(
                    old, k,
                    "two uses of one binder in one node at different distances"
                );
            }
        }
    }
    out
}

/// Print a term: locals as `#k`, globals and siblings by name, operator applications bracketed.
fn show(g: &GlobalTable, src: &str, ast: &Ast, t: TmRef) -> String {
    show_with(g, src, ast, t, &indices_of(src))
}

fn show_with(
    g: &GlobalTable,
    src: &str,
    ast: &Ast,
    t: TmRef,
    ix: &crate::hash::Map<(u32, u32, u32), u32>,
) -> String {
    let show = |g: &GlobalTable, src: &str, ast: &Ast, t: TmRef| show_with(g, src, ast, t, ix);
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let at = ast.span(t);
    let head = |h: &Head| match h {
        Head::Local(id) => ix
            .get(&(at.start, at.end, id.place().expect("a written binder")))
            .map_or("#?".to_string(), |k| format!("#{k}")),
        Head::Global(id, _) => g.get(*id).name.clone(),
        Head::FromOutside(id) => format!("^{}", g.get(*id).name),
        Head::Con(cs) => g.get(cs[0]).name.to_string(),
        Head::Sibling(t) => format!("~{}", toks.text(src, *t)),
        Head::Where(t) => format!("W{}", toks.text(src, *t)),
        Head::Hole {
            contents: Some(_), ..
        } => "{!…!}".into(),
        Head::Hole { .. } => "?".into(),
        Head::Placeholder => "_".into(),
        Head::Derived(it) => {
            let mark = if it.from_outside { "^" } else { "" };
            format!("{mark}{}.{:?}", g.get(it.sort).name, it.which)
        }
        Head::Opened { k } => format!("opened#{k}"),
        Head::ProjOf { of, field } => {
            format!("({} {})", show(g, src, ast, *of), toks.text(src, *field))
        }
    };
    match ast.get(t) {
        Tm::Head(h) => head(h),
        Tm::App(f, Arg::Explicit(a)) => {
            format!("({} {})", show(g, src, ast, *f), show(g, src, ast, *a))
        }
        Tm::App(f, Arg::Named(_, a)) => {
            format!("({} {{={}}})", show(g, src, ast, *f), show(g, src, ast, *a))
        }
        Tm::App(f, Arg::Levels(ls)) => format!("({} {{{}}})", show(g, src, ast, *f), ls.len()),
        Tm::OpApp { op, args, .. } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| a.map_or("□".into(), |a| show(g, src, ast, a)))
                .collect();
            format!("[{} {}]", head(op), args.join(" "))
        }
        Tm::Proj(e, _) => format!("{}.f", show(g, src, ast, *e)),
        Tm::ProjN(e, k, _) => format!("{}.{k}", show(g, src, ast, *e)),
        Tm::Lam(bs, b) => format!("(λ{} {})", bs.len(), show(g, src, ast, *b)),
        Tm::Pi(bs, c) => {
            let ds: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            format!("(Π {} {})", ds.join(" "), show(g, src, ast, *c))
        }
        Tm::Ext(dims, a, fs) => format!(
            "(Ext {} {} {}faces)",
            dims.len(),
            show(g, src, ast, *a),
            fs.len()
        ),
        Tm::Sub(a, fs) => format!("(Sub {} {}faces)", show(g, src, ast, *a), fs.len()),
        Tm::Times(bs) => {
            let cs: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            format!("(× {})", cs.join(" "))
        }
        Tm::Type(Level::Num(n)) => format!("Type{n}"),
        Tm::Type(Level::Param(k)) => format!("Typeℓ{k}"),
        Tm::Type(_) => "Type…".into(),
        Tm::I => "𝕀".into(),
        Tm::Dim(Dim::Zero) => "0".into(),
        Tm::Dim(Dim::One) => "1".into(),
        Tm::Elim { cases, .. } => format!("(elim {}cases)", cases.len()),
        Tm::Hcom { .. } => "(hcom…)".into(),
        Tm::Coe { .. } => "(coe…)".into(),
        other => format!("{other:?}"),
    }
}

fn fun<'g>(groups: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> &'g Scoped {
    fn find<'g>(gs: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> Option<&'g Scoped> {
        for g in gs {
            match &g.kind {
                ScopedKind::Function { name: n, .. } if txt(*n) == name => return Some(g),
                ScopedKind::Mutual(ms) => {
                    if let Some(g) = find(ms, name, txt) {
                        return Some(g);
                    }
                }
                _ => {}
            }
        }
        None
    }
