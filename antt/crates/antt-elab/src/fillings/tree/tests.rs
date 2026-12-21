// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The writers of `tree.rs` held to the items' content hashes (`antt_text::digest`), and its digests to what the module says
//! of them.

use super::*;
use crate::project::{PROJECT_FILE, Project};
use crate::session::{
    CheckOptions, Checked, Status, Verdict, check_file_with, check_library, check_path,
};
use antt_terms::StackBudget;
use antt_terms::level::LevelParam;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::syntax::{
    ConRef, DataId, DefId, Ix, LevelId, Lit, MetaId, Name, RecordId, SortRef,
};
use antt_text::digest::Hashed as _;
use antt_text::digest::hash_term;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The kernel's stream of the term at `root` and its closing byte (`docs/export-format.md`, section 2):
/// each node's record where it is first reached, its children's streams at their places in it; a tree
/// met again as tag 0 and the ordinal of its first occurrence. `forms` takes the tags written.
fn stream(source: Source<'_>, root: TmId, out: &mut Vec<u8>, forms: &mut BTreeSet<u8>) {
    enum Todo {
        Bytes(Vec<u8>),
        Node(TmId),
    }
    let mut met: Map<TreeDigest, u32> = Map::new();
    let mut trees = Walk::over(source.ts, source.names, source.rename);
    let mut record = Parts::default();
    let mut todo = vec![Todo::Node(root)];
    while let Some(next) = todo.pop() {
        let t = match next {
            Todo::Bytes(b) => {
                out.extend(b);
                continue;
            }
            Todo::Node(t) => t,
        };
        let tree = trees.term(t);
        if let Some(ordinal) = met.get(&tree) {
            out.push(0);
            out.extend(ordinal.to_le_bytes());
            continue;
        }
        met.insert(
            tree,
            u32::try_from(met.len()).expect("fewer than 2³² nodes"),
        );
        record.clear();
        source.node(t, &mut record);
        forms.insert(record.bytes[0]);
        // (pushed in reverse, so that they are popped in order)
        let from = todo.len();
        record.in_order(|part| {
            todo.push(match part {
                Part::Bytes(b) => Todo::Bytes(b.to_vec()),
                Part::Term(k) => Todo::Node(k),
            })
        });
        todo[from..].reverse();
    }
    out.push(255);
}

/// SHA-256 of the message `write` writes, with each root's stream at its place: the content hash, if
/// the message and the records are the kernel's.
fn as_the_kernel(
    source: Source<'_>,
    forms: &mut BTreeSet<u8>,
    write: impl FnOnce(&mut Parts),
) -> Digest {
    let (mut m, mut bytes) = (Parts::default(), Vec::new());
    write(&mut m);
    m.in_order(|part| match part {
        Part::Bytes(b) => bytes.extend_from_slice(b),
        Part::Term(root) => stream(source, root, &mut bytes, forms),
    });
    Sha256::digest(&bytes)
}

/// antt's own directory.
fn antt() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// (Holes allowed, so that the fixtures with holes give definitions without a body, as those with axioms do.)
fn options(stack: StackBudget) -> CheckOptions {
    CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(stack)
    }
}

/// What the session holds, if the text was read to its end and each declaration was admitted, is an axiom or has
/// holes.
fn taken_whole(checked: Checked, whose: &str) -> Globals {
    assert!(checked.stopped.is_none(), "{whose}: stopped");
    for d in &checked.decls {
        let taken = matches!(
            d.status,
            Status::Admitted | Status::Axiom | Status::HasHoles
        );
        assert!(taken, "{whose}: {} is {:?}", d.name, d.status);
    }
    checked.globals
}

/// What the session of a text alone holds.
fn session(src: &str) -> Globals {
    let src = src.to_string();
    antt_terms::with_large_stack(move |stack| {
        taken_whole(check_file_with(&src, options(stack)), &src)
    })
}

/// What one session holds of the first library of the project file in `tree`, admitted in full.
fn library(tree: &str, stack: StackBudget) -> Globals {
    let project = Project::read(&antt().join(tree).join(PROJECT_FILE)).expect("a project file");
    let checked = check_library(&project, 0, options(stack)).expect("checked");
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    assert!(
        checked.unusable.is_empty()
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
        "{tree} is not admitted in full"
    );
    checked.globals
}

/// Every `.antt` file under `dir`, sorted.
fn texts_under(dir: &Path) -> Vec<PathBuf> {
    let (mut dirs, mut files) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(d).expect("a directory") {
            let p = e.expect("an entry").path();
            match p.is_dir() {
                true => dirs.push(p),
                false if p.extension().is_some_and(|x| x == "antt") => files.push(p),
                false => {}
            }
        }
    }
    files.sort();
    files
}

/// What has been held to the content hashes.
#[derive(Default, Debug)]
struct Pinned {
    definitions: usize,
    of_them_without_a_body: usize,
    data_declarations: usize,
    constructors_with_dimensions: usize,
    record_declarations: usize,
    /// the tags of the forms in them
    forms: BTreeSet<u8>,
}

impl Pinned {
    /// Every item of `g`: each message, read as `antt_text::digest` writes it, hashes to the item's content hash.
    fn take(&mut self, whose: &str, g: &Globals) {
        let source = Source {
            ts: g.terms(),
            names: g,
            rename: &unrenamed,
        };
        let forms = &mut self.forms;
        for d in g.defs().iter().flatten() {
            let interface = as_the_kernel(source, forms, |m| def_interface(d, m));
            let id = g.lookup(&d.name).expect("held");
            assert_eq!(
                Some(interface),
                g.iface_hash(id),
                "{whose}: {}'s interface",
                d.name
            );
            let body = as_the_kernel(source, forms, |m| def_body(d, m));
            assert_eq!(Some(body), g.body_hash(id), "{whose}: {}'s body", d.name);
            self.definitions += 1;
            self.of_them_without_a_body += usize::from(d.body.is_assumed());
        }
        for d in g.datas().iter().flatten() {
            let whole = as_the_kernel(source, forms, |m| data(d, m));
            assert_eq!(
                Some(whole),
                g.data_hash(d.id),
                "{whose}: data {}",
                d.sorts[0].name
            );
            self.data_declarations += 1;
            self.constructors_with_dimensions += d.cons.iter().filter(|c| c.dims > 0).count();
        }
        for r in g.records().iter().flatten() {
            let whole = as_the_kernel(source, forms, |m| record(g.terms(), r, m));
            assert_eq!(
                Some(whole),
                g.record_hash(r.id),
                "{whose}: record {}",
                r.name
            );
            self.record_declarations += 1;
        }
    }
}

/// This fails if a byte of a node's record or of an item's message is not the kernel's.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_item_of_the_accept_fixtures_and_of_lib_is_written_as_the_kernel_hashes_it() {
    let (fixtures, lib) = antt_terms::with_large_stack(|stack| {
        let (mut fixtures, mut lib) = (Pinned::default(), Pinned::default());
        let texts = texts_under(&antt().join("fixtures/surface/accept"));
        assert!(texts.len() > 300, "only {} accept fixtures", texts.len());
        // (one session at a time: each reserves much address space)
        for path in &texts {
            let src = std::fs::read_to_string(path).expect("readable");
            let whose = path.display().to_string();
            let g = taken_whole(check_path(path, &src, options(stack)), &whose);
            fixtures.take(&whose, &g);
        }
        lib.take("lib", &library("lib", stack));
        (fixtures, lib)
    });
    println!("the accept fixtures (each session's prelude counted anew): {fixtures:?}");
    println!("lib: {lib:?}");
    // (so that the test cannot come to hold nothing of a kind)
    assert!(
        fixtures.definitions > 10_000
            && fixtures.of_them_without_a_body > 10
            && fixtures.data_declarations > 300
            && fixtures.constructors_with_dimensions > 30
            && fixtures.record_declarations > 30,
        "{fixtures:?}"
    );
    assert!(
        lib.definitions > 300 && lib.data_declarations > 10 && lib.record_declarations > 0,
        "{lib:?}"
    );
}

/// The same over the three ported libraries, side by side, and [`copied_both_ways`] over them.
#[test]
#[ignore = "it elaborates the ported libraries"]
fn the_ported_libraries_are_written_as_the_kernel_hashes_them_and_sharing_does_not_count() {
    let ports = ["port/cubical", "port/collections", "port/seplogic"].map(|tree| {
        std::thread::spawn(move || {
            antt_terms::with_large_stack(move |stack| {
                let (g, mut pinned) = (library(tree, stack), Pinned::default());
                pinned.take(tree, &g);
                println!("{tree}: {pinned:?}");
                (pinned.definitions, copied_both_ways(tree, &g).0)
            })
        })
    });
    for port in ports {
        let (definitions, copied) = port.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        assert!(definitions > 700 && copied > 700, "{definitions}, {copied}");
    }
}

/// Names for references to items that do not exist: by number.
struct Numbered;

impl RefNames for Numbered {
    fn def_name(&self, d: DefId) -> Arc<str> {
        format!("d{}", d.0).into()
    }
    fn sort_name(&self, s: SortRef) -> Arc<str> {
        format!("s{}.{}", s.data.0, s.sort).into()
    }
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
        (
            format!("s{}", c.data.0).into(),
            format!("c{}", c.con).into(),
        )
    }
    fn record_name(&self, r: RecordId) -> Arc<str> {
        format!("r{}", r.0).into()
    }
    fn ext_name(&self, x: ExtIx) -> &'static str {
        TOYS[x.index()].name()
    }
}

/// An extension that only has a name, for literals to belong to.
#[derive(Debug)]
struct Toy(&'static str);

impl NativeExtension for Toy {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "for these tests"
    }
}

static TOYS: [ExtensionRef; 2] = [&Toy("one"), &Toy("two")];

fn toy(name: &str) -> ExtIx {
    NativeRegistry::new(&TOYS).get(name).expect("registered").0
}

fn literal(ts: &Terms, ext: &str, bytes: &[u8]) -> Tm {
    let ext = toy(ext);
    let bytes = bytes.into();
    Tm::Lit(ts.lit(Lit { ext, bytes }).0)
}

/// The variables of indices 0 to N − 1, each a node of its own.
fn vars<const N: usize>(ts: &Terms) -> [TmId; N] {
    std::array::from_fn(|i| ts.add(Tm::Var(Ix(i as u32))))
}

/// One term of each form, its children different variables. They are not well typed, and need not be:
/// an encoder reads one node at a time. (A form added to the kernel stops [`Copier::make`] from
/// compiling: add it there, here, and to the tags that the tests below expect.)
fn one_of_each_form(ts: &Terms) -> Vec<TmId> {
    let [a, b, c, d, e, f, g] = vars(ts);
    let (x, y) = (ts.name("x"), ts.name("y"));
    let levels = [Level::constant(1), Level::param(LevelParam(0), 2)].map(|l| ts.level(l));
    let ls = ts.level_args(&levels);
    let (data, fields) = (DataId(1), ts.fields(&[(x, a), (y, b)]));
    let (sort, con) = (SortRef { data, sort: 2 }, ConRef { data, con: 2 });
    let run = |kids: &[TmId]| ts.args(kids);
    let forms = [
        Tm::Var(Ix(7)),
        Tm::Def(DefId(1), ls),
        Tm::Let(x, a, b, c),
        Tm::The(a, b),
        Tm::Type(levels[1]),
        Tm::Pi(x, a, b),
        Tm::Lam(x, a),
        Tm::App(a, b),
        Tm::RecTy(fields),
        Tm::Rec(fields),
        Tm::Proj(a, x),
        Tm::Meta(MetaId(3)),
        Tm::DataTy(sort, ls),
        Tm::Con(con, run(&[a, b])),
        literal(ts, "one", &[1, 2, 3]),
        Tm::Elim(sort, ls),
        Tm::PathCon(con, ls),
        Tm::RecordTy(RecordId(1), ls),
        Tm::IType,
        Tm::I0,
        Tm::I1,
        Tm::CofType,
        Tm::CofEq(a, b),
        Tm::CofAnd(a, b),
        Tm::CofOr(a, b),
        Tm::CofTop,
        Tm::CofBot,
        Tm::PrfType(a),
        Tm::Prf,
        Tm::Bind(x, a),
        Tm::ILam(x, a),
        Tm::CLam(x, a),
        Tm::LamP(a, b),
        Tm::Ext(x, a),
        Tm::ExtBody(a, b),
        Tm::ExtLam(x, a),
        Tm::ExtApp(run(&[a, b, c])),
        Tm::SubTy(a, b, c),
        Tm::InS(a),
        Tm::OutS(a),
        Tm::Sys(run(&[a, b])),
        Tm::Coe(a, b, c, d),
        Tm::FCoe(a, b, c, d),
        Tm::TCoe(run(&[a, b, c, d, e])),
        Tm::Spec(run(&[a, b])),
        Tm::HCom(run(&[a, b, c, d, e, f])),
        Tm::V(a, b, c, d),
        Tm::VIn(run(&[a, b, c, d, e, f])),
        Tm::VProj(run(&[a, b, c, d, e])),
        Tm::Box(run(&[a, b, c, d, e, f, g])),
        Tm::Cap(run(&[a, b, c, d, e, f])),
    ];
    forms.map(|form| ts.add(form)).to_vec()
}

/// Makes nodes in an arena, sharing nothing, or all that can be shared: then equal nodes (binders'
/// names and all) are made once.
struct Copier<'a> {
    ts: &'a Terms,
    shared: Option<Shared>,
}

/// What a [`Copier`] that shares has made, by content. (Levels, names and literals the arena itself
/// keeps by content.)
#[derive(Default)]
struct Shared {
    nodes: Map<Tm, TmId>,
    args: Map<Vec<TmId>, Args>,
    fields: Map<Vec<(Name, TmId)>, Fields>,
    levels: Map<Vec<LevelId>, LevelArgs>,
    /// the copy of each node copied
    copies: Map<TmId, TmId>,
}

impl<'a> Copier<'a> {
    fn sharing_nothing(ts: &'a Terms) -> Copier<'a> {
        Copier { ts, shared: None }
    }

    fn sharing_all(ts: &'a Terms) -> Copier<'a> {
        let shared = Some(Shared::default());
        Copier { ts, shared }
    }

    fn args(&mut self, kids: &[TmId]) -> Args {
        let ts = self.ts;
        match &mut self.shared {
            Some(s) => *(s.args.entry(kids.to_vec())).or_insert_with(|| ts.args(kids)),
            None => ts.args(kids),
        }
    }

    fn fields(&mut self, like: Fields, kids: &[TmId]) -> Fields {
        let ts = self.ts;
        let fs: Vec<(Name, TmId)> = (kids.iter().enumerate())
            .map(|(k, &kid)| (ts.field(like, k).0, kid))
            .collect();
        match &mut self.shared {
            Some(s) => *(s.fields.entry(fs.clone())).or_insert_with(|| ts.fields(&fs)),
            None => ts.fields(&fs),
        }
    }

    fn levels(&mut self, like: LevelArgs) -> LevelArgs {
        let ts = self.ts;
        let ls: Vec<LevelId> = (0..like.len()).map(|k| ts.level_arg_id(like, k)).collect();
        match &mut self.shared {
            Some(s) => *(s.levels.entry(ls.clone())).or_insert_with(|| ts.level_args(&ls)),
            None => ts.level_args(&ls),
        }
    }

    /// A node of `like`'s form, carrying what `like` carries, with the children `kids`.
    fn make(&mut self, like: Tm, kids: &[TmId]) -> TmId {
        let mut rest = kids.iter().copied();
        let mut k = || rest.next().expect("as many children as the form takes");
        let node = match like {
            Tm::Var(_)
            | Tm::Type(_)
            | Tm::Meta(_)
            | Tm::Lit(_)
            | Tm::IType
            | Tm::I0
            | Tm::I1
            | Tm::CofType
            | Tm::CofTop
            | Tm::CofBot
            | Tm::CofSym(_)
            | Tm::Prf => like,
            Tm::Def(d, ls) => Tm::Def(d, self.levels(ls)),
            Tm::DataTy(s, ls) => Tm::DataTy(s, self.levels(ls)),
            Tm::Elim(s, ls) => Tm::Elim(s, self.levels(ls)),
            Tm::PathCon(c, ls) => Tm::PathCon(c, self.levels(ls)),
            Tm::RecordTy(r, ls) => Tm::RecordTy(r, self.levels(ls)),
            Tm::Let(x, ..) => Tm::Let(x, k(), k(), k()),
            Tm::The(..) => Tm::The(k(), k()),
            Tm::Pi(x, ..) => Tm::Pi(x, k(), k()),
            Tm::Lam(x, _) => Tm::Lam(x, k()),
            Tm::App(..) => Tm::App(k(), k()),
            Tm::RecTy(fs) => Tm::RecTy(self.fields(fs, kids)),
            Tm::Rec(fs) => Tm::Rec(self.fields(fs, kids)),
            Tm::Proj(_, f) => Tm::Proj(k(), f),
            Tm::Con(c, _) => Tm::Con(c, self.args(kids)),
            Tm::CofEq(..) => Tm::CofEq(k(), k()),
            Tm::CofAnd(..) => Tm::CofAnd(k(), k()),
            Tm::CofOr(..) => Tm::CofOr(k(), k()),
            Tm::PrfType(_) => Tm::PrfType(k()),
            Tm::Bind(x, _) => Tm::Bind(x, k()),
            Tm::ILam(x, _) => Tm::ILam(x, k()),
            Tm::CLam(x, _) => Tm::CLam(x, k()),
            Tm::LamP(..) => Tm::LamP(k(), k()),
            Tm::Ext(x, _) => Tm::Ext(x, k()),
            Tm::ExtBody(..) => Tm::ExtBody(k(), k()),
            Tm::ExtLam(x, _) => Tm::ExtLam(x, k()),
            Tm::ExtApp(_) => Tm::ExtApp(self.args(kids)),
            Tm::SubTy(..) => Tm::SubTy(k(), k(), k()),
            Tm::InS(_) => Tm::InS(k()),
            Tm::OutS(..) => Tm::OutS(k()),
            Tm::Sys(_) => Tm::Sys(self.args(kids)),
            Tm::Coe(..) => Tm::Coe(k(), k(), k(), k()),
            Tm::FCoe(..) => Tm::FCoe(k(), k(), k(), k()),
            Tm::TCoe(_) => Tm::TCoe(self.args(kids)),
            Tm::Spec(_) => Tm::Spec(self.args(kids)),
            Tm::HCom(_) => Tm::HCom(self.args(kids)),
            Tm::V(..) => Tm::V(k(), k(), k(), k()),
            Tm::VIn(_) => Tm::VIn(self.args(kids)),
            Tm::VProj(_) => Tm::VProj(self.args(kids)),
