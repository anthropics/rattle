// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The per-declaration reuse rule, one part at a time:
//! inputs of a declaration group's cache key and the eight sources of recorded reads,
//! numbered as at the head of antt-elab's `incr/mod.rs`. `incremental_oracle.rs` edits at random, where a
//! second part often hides a broken one. A case here says which part acts, or judges one read by itself.

mod common;

use antt_elab::incr::ReadKind::{
    BeginsAPath, Body, Brought, ConShared, Entails, HeaderBrings, Iface, Instances, ModuleNamed,
    NameTaken, Named, RestsOn, Scope, Standing,
};
use antt_elab::incr::{Read, ReadKind, first_stale_read};
use antt_elab::session::{CheckOptions, Checked, NotUsed, RecordUse, check_path};
use antt_text::digest::Hashed as _;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// The two texts of a case.
type Texts<'t> = (&'t str, &'t str);

/// Where [`check`] checks a text: as module `Blocks` of the `incr` fixture library.
fn file() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/surface/libraries/incr/src/Blocks.antt")
        .canonicalize()
        .expect("Blocks.antt")
}

fn check(text: &str, options: CheckOptions) -> Checked {
    let c = check_path(&file(), text, options);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    c
}

fn with_holes() -> CheckOptions {
    CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
    }
}

/// A directory of one case's own, removed when dropped. (`check_path` records reads only with a cache.)
struct Cache {
    dir: PathBuf,
}
impl Cache {
    fn new(tag: &str) -> Cache {
        let dir =
            std::env::temp_dir().join(format!("antt-rule-parts-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Cache { dir }
    }
    fn options(&self, options: CheckOptions) -> CheckOptions {
        let cache = Some(antt_elab::session::Cache {
            dir: self.dir.clone(),
            threads: 0,
        });
        CheckOptions { cache, ..options }
    }
    fn check_under(&self, text: &str, options: CheckOptions) -> Checked {
        check(text, self.options(options))
    }
    fn check(&self, text: &str) -> Checked {
        self.check_under(text, with_holes())
    }
}
impl Drop for Cache {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// What a check tells: each declaration's report, except what it cost (steps, memory, counters) and what
/// was done about its record; the hashes of the module's kernel items; the hashes of its table rows.
fn told(c: &Checked, text: &str) -> String {
    let mut s = String::new();
    for d in &c.decls {
        let (kind, signature, status) = (d.kind.name(), d.signature.name(), d.status.name());
        let _ = writeln!(
            s,
            "{} {kind} {:?} {signature} {status} assumed={}",
            d.name, d.span, d.assumed
        );
        for e in &d.errors {
            let _ = writeln!(s, "  error: {}", e.render(text));
        }
        let obligations: Vec<_> = (d.obligations.iter())
            .map(antt_elab::report::obligation_text)
            .collect();
        let auxiliary: Vec<_> = (d.auxiliary.iter())
            .map(|a| (&a.name, &a.what, &a.ty, &a.body))
            .collect();
        let _ = writeln!(
            s,
            "  {:?} {obligations:?} {:?} {:?} {:?} {auxiliary:?}",
            d.goals, d.depends_on_unadmitted, d.depends_on_holes, d.noted
        );
    }
    let prefix = format!("{}.", c.module.as_deref().expect("a module"));
    let own = |n: &str| n.starts_with(&prefix);
    for d in c.globals.defs().iter().flatten().filter(|d| own(&d.name)) {
        let id = c.globals.lookup(&d.name).expect("held");
        let (iface_hash, body_hash) = (c.globals.iface_hash(id), c.globals.body_hash(id));
        let _ = writeln!(s, "{} {iface_hash:?} {body_hash:?}", d.name);
    }
    for x in c
        .globals
        .datas()
        .iter()
        .flatten()
        .filter(|x| own(&x.sorts[0].name))
    {
        let hash = c.globals.data_hash(x.id).expect("held");
        let _ = writeln!(s, "{} {hash:?}", x.sorts[0].name);
    }
    for r in c
        .globals
        .records()
        .iter()
        .flatten()
        .filter(|r| own(&r.name))
    {
        let hash = c.globals.record_hash(r.id).expect("held");
        let _ = writeln!(s, "{} {hash:?}", r.name);
    }
    let mut rows: Vec<String> = rows_of(c)
        .filter(|(name, _)| own(name))
        .map(|(name, g)| format!("{name} {:?}", c.table.rhash(&c.globals, g)))
        .collect();
    rows.sort();
    s + &rows.join("\n")
}

/// The elaborator's table rows, one to a declared name, each under the name a recorded read finds it by.
fn rows_of(c: &Checked) -> impl Iterator<Item = (std::sync::Arc<str>, antt_elab::ast::GlobalId)> {
    (0..c.table.len()).map(|i| {
        let g = antt_elab::ast::GlobalId(i as u32);
        (c.table.stable_name(&c.globals, g), g)
    })
}

fn refused(c: &Checked) -> Vec<&str> {
    let with_errors = c.decls.iter().filter(|d| !d.errors.is_empty());
    with_errors.map(|d| &*d.name).collect()
}

/// [`RecordUse::word`], and after a word that begins "stale-" the name of the read.
fn said(c: &Checked, group: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == group).expect(group);
    match &d.record {
        RecordUse::NotInstalled {
            why: NotUsed::Stale { name, .. },
            ..
        } => format!("{} {name}", d.record.word()),
        other => other.word().to_string(),
    }
}

/// Asserts: `before` has no errors; a check of `after` over the cache it left (the warm check) tells what
/// one with no cache tells, with errors in `refuses` alone; [`said`] gives each group of `says` its word.
fn pairs(tag: &str, (before, after): Texts, says: &[(&str, &str)], refuses: &[&str]) {
    let cache = Cache::new(tag);
    let first = cache.check(before);
    assert_eq!(refused(&first), [""; 0], "{tag}: the first text has errors");
    let (warm, fresh) = (cache.check(after), check(after, with_holes()));
    assert_eq!(
        refused(&fresh),
        refuses,
        "{tag}: which declarations of the second text have errors, with no cache"
    );
    for (group, says) in says {
        assert_eq!(said(&warm, group), *says, "{tag}: the record of {group}");
    }
    let (warm, fresh) = (told(&warm, after), told(&fresh, after));
    assert_eq!(warm, fresh, "{tag}: over the cache against with no cache");
}

/// [`pairs`] with one group.
fn pair(tag: &str, texts: Texts, group: &str, says: &str, refuses: &[&str]) {
    pairs(tag, texts, &[(group, says)], refuses);
}

/// Whether `read`, by itself, no longer reads the same in the session of `c`.
fn is_stale_in(read: &Read, c: &Checked) -> bool {
    let by_name: antt_elab::hash::Map<_, _> = rows_of(c).collect();
    let find = |n: &str| by_name.get(n).copied();
    first_stale_read(std::slice::from_ref(read), &find, &c.table, &c.globals).is_some()
}

/// Whether the session of `c` has what a read of this kind looks up by `name`: a row, or a kernel item.
fn is_there(c: &Checked, kind: ReadKind, name: &str) -> bool {
    let item = || c.globals.lookup(name).is_some();
    match kind {
        Scope => rows_of(c).any(|(n, _)| &*n == name),
        Iface => item() || c.globals.lookup_data(name).is_some(),
        Body | Entails => item(),
        ConShared | NameTaken | ModuleNamed | Standing | Brought | HeaderBrings | Named
        | RestsOn | Instances | BeginsAPath => {
            panic!("{kind:?} records an answer, not an item")
        }
    }
}

/// Asserts: `group`, admitted in the first text, records a read of `name` of that kind; the read holds
/// there and is stale in the second text, for which [`is_there`] gives `there` (`None`: not asked).
fn judged(
    tag: &str,
    (before, after): Texts,
    group: &str,
    (kind, name): (ReadKind, &str),
    there: Option<bool>,
) {
    let after_tag = format!("{tag}-after");
    let (first, second) = (Cache::new(tag), Cache::new(&after_tag));
    let (a, b) = (first.check(before), second.check(after));
    let recorded = a.group_records.iter().find(|g| g.name == group);
    let recorded = recorded.unwrap_or_else(|| panic!("{tag}: no group {group}"));
    assert!(recorded.admitted, "{tag}: {group} is not admitted");
    let read = (recorded.reads.iter()).find(|r| r.kind == kind && &*r.name == name);
    let read = read.unwrap_or_else(|| {
        let all: Vec<_> = (recorded.reads.iter().map(|r| (r.kind, &*r.name))).collect();
        panic!("{tag}: {group} records no {kind:?} read of {name}: {all:?}")
    });
    let (made, second) = (is_stale_in(read, &a), is_stale_in(read, &b));
    assert!(
        !made,
        "{tag}: the read is stale in the session that made it"
    );
    assert!(second, "{tag}: the read still holds in the second text");
    if let Some(there) = there {
        let now = is_there(&b, kind, name);
        assert_eq!(
            now, there,
            "{tag}: whether {name} is there in the second text"
        );
    }
}

/// [`judged`] of something that is still there.
fn a_read(tag: &str, texts: Texts, group: &str, read: (ReadKind, &str)) {
    judged(tag, texts, group, read, Some(true));
}

const B: &str = "data B : Type 0 where\n  t : B\n\n";
const D: &str = "data D : Type 0 where\n  c : D\n\n";
const E: &str = "data E : Type 0 where\n  c : E\n\n";

/// The group's own text, white space too: a recorded report places a goal by its offset in that text.
#[test]
fn the_group_s_text_is_in_the_key() {
    let text = |gap: &str| format!("{B}h : B\nh ={gap}?\n");
    let says = [("B", "installed"), ("h", "no-match")];
    pairs("text", (&text(" "), &text("    ")), &says, &[]);
}

#[test]
fn what_a_name_resolves_to_is_in_the_key() {
    pair(
        "global",
        (
            "from incr.Base use ℕ, one, two\n\nabbrev pub u : ℕ\nu = one\n",
            "from incr.Base use ℕ, two\n\nabbrev pub one : ℕ\none = two\n\nabbrev pub u : ℕ\nu = one\n",
        ),
        "u",
        "no-match",
        &[],
    );
    let con = |x: &str| {
        format!(
            "data {x} : Type 0 where\n  c : {x}\n\nabbrev T : Type 0\nT = {x}\n\nabbrev u : T\nu = c\n"
        )
    };
    pair("constructor", (&con("X"), &con("Y")), "u", "no-match", &[]);
}

/// Every constructor that the written name `c` could mean (its candidates), not the first alone: with
/// two, a `c` whose type is not known is refused. In a term and in a pattern.
#[test]
fn all_the_candidates_of_a_constructor_are_in_the_key() {
    let text = |e: &str| format!("{B}{D}{e}abbrev u : B\nu = let x = c in t\n");
    pair("candidates", (&text(""), &text(E)), "u", "no-match", &["u"]);
    // (in one order, which no line decides)
    let order = |a: &str, b: &str| {
        format!(
            "from incr.Base use ℕ, zero, {a} as s, {b} as s\n\nabbrev pub pick : ℕ\npick = s zero\n"
        )
    };
    let (before, after) = (order("suc", "flip"), order("flip", "suc"));
    pair(
        "candidates-order",
        (&before, &after),
        "pick",
        "installed",
        &[],
    );
    // (the module's own stand as it declares them, and `search` takes the first that fits)
    let held = |first: &str, second: &str| {
        format!(
            "{first}{second}data H : Type 1 where\n  hold : (X : Type 0) → X → H\n\nabbrev u : H\nu = search (hold, c)\n"
        )
    };
    pair(
        "candidates-declared",
        (&held(D, E), &held(E, D)),
        "u",
        "no-match",
        &[],
    );
    let pattern = |e: &str| format!("{B}{D}{e}abbrev f : D → B\nf c = t\n");
    pair("pattern", (&pattern(""), &pattern(E)), "f", "no-match", &[]);
}

/// The `mod _` blocks around it: the parameters, which one another's type uses, how many stand above.
#[test]
fn the_enclosing_blocks_are_in_the_key() {
    let tele = |x: &str| format!("{B}mod _ (x : {x}) where\n  abbrev f : B\n  f = x\n");
    pair(
        "block-telescope",
        (&tele("B"), &tele("B → B")),
        "f",
        "no-match",
        &["f"],
    );
    let local = |p: &str| {
        format!("{B}mod _ (x y : B) (p : Id B {p}) where\n  abbrev f : Id B x y\n  f = p\n")
    };
    pair(
        "block-local",
        (&local("x y"), &local("y x")),
        "f",
        "no-match",
        &["f"],
    );
    let f = "mod _ (x : B) where\n  abbrev f : B\n  f = x\n";
    pair(
        "block-number",
        (
            &format!("{B}{f}"),
            &format!(
                "{B}mod _ (y : B) where\n  abbrev g : B\n  g = y\n\n{f}\n  abbrev f3 : B\n  f3 = f\n"
            ),
        ),
        "f",
        "no-match",
        &[],
    );
}

/// The text of a block's telescope: `?0 x` is read as a blank and `_ x` is refused, and the two have one tree.
#[test]
fn the_text_of_an_enclosing_telescope_is_in_the_key() {
    let text = |blank: &str| {
        format!("{B}mod _ (x : B) (p : Id ({blank} x) x x) where\n  abbrev f : B\n  f = x\n")
    };
    pair(
        "block-text",
        (&text("?0"), &text("_")),
        "f",
        "no-match",
        &["f"],
    );
    // (a written `o` hides the block's from `simp`, and the name of a field that is passed over does not)
    let text = |pattern: &str| {
        format!(
            "data R : Type 0 where\n  a b : R\n\ndata P : Type 0 where\n  p q : P\n\ndata D : Type 0 where\n  d : ⦃o : R⦄ → D\n\nabbrev g : R → P\ng a = p\ng b = q\n\nlem : Path R a b → Path P p q\nlem h = λ i. g (h i)\n\nabbrev Q : Path P p q → Type 0\nQ _ = P\n\nmod _ (o : Path R a b) (e : D) (x : elim e as (λ _. Type 0) [ {pattern} ↦ Q (simp lem) ]) where\n  abbrev f : P\n  f = p\n"
        )
    };
    let texts = (&*text("d"), &*text("d ⦃o⦄"));
    pair("block-field", texts, "f", "no-match", &["f"]);
}

/// The level parameters of the blocks around it, by name: they lead its own, and its text does not hold them.
#[test]
fn the_level_parameters_of_the_enclosing_blocks_are_in_the_key() {
    let text = |l: &str| format!("{B}mod _ {{{l}}} where\n  abbrev f : B\n  f = t\n");
    let texts = (&*text("ℓ"), &*text("κ"));
    pair("block-levels", texts, "f", "no-match", &[]);
}

/// The key of the group `u` of `text`, checked as the module `module` of the `incr` fixture library.
fn key_of_u(tag: &str, module: &str, text: &str, options: CheckOptions) -> antt_text::hash::Digest {
    let cache = Cache::new(tag);
    let path = file().with_file_name(format!("{module}.antt"));
    let c = check_path(&path, text, cache.options(options));
    assert!(c.stopped.is_none(), "{tag}: {:?}", c.stopped);
    let u = c.group_records.iter().find(|g| g.name == "u");
    let key = u.unwrap_or_else(|| panic!("{tag}: no group u")).key;
    key.expect("the module has a pack")
}

/// The module's name, and the native extensions that the run allows. No run shows what either is there for. A pack of
/// records is one module's, so a group is never looked up among another module's. And a text that names nothing of an
/// extension elaborates alike with it and without. So the keys themselves are compared.
#[test]
fn the_module_s_name_and_the_native_extensions_are_in_the_key() {
    // (it names nothing of its module: such a name would bring the module's into the key)
    let text = "abbrev u : Type 1\nu = Type 0\n";
    let key = |tag, module, options| key_of_u(tag, module, text, options);
    let plain = key("key-plain", "Blocks", with_holes());
    assert_eq!(plain, key("key-again", "Blocks", with_holes()));
    assert_ne!(plain, key("key-module", "Cands", with_holes()));
    let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat");
    let natives = natives.expect("nat is offered");
    let with_nat = CheckOptions {
        natives,
        ..with_holes()
    };
    assert_ne!(plain, key("key-natives", "Blocks", with_nat));
}

/// The step limit: what was admitted under the default one is not taken for admitted under a lower one.
#[test]
fn the_step_limit_is_in_the_key() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev add : N → N → N\nadd z n = n\nadd (s m) n = s (add m n)\n\nabbrev mul : N → N → N\nmul z n = z\nmul (s m) n = add n (mul m n)\n\nabbrev four : N\nfour = s (s (s (s z)))\n\nabbrev u : {x : N} → Id N x (mul four (mul four four)) → Id N (mul (mul four four) four) x\nu refl = refl\n";
    let cache = Cache::new("limits");
    assert_eq!(refused(&cache.check(text)), [""; 0]);
    let mut some_refused = false;
    for max_steps in [250, 1000, 4000, 16000] {
        let mut low = with_holes();
        low.limits.max_steps = max_steps;
        let (warm, fresh) = (cache.check_under(text, low.clone()), check(text, low));
        some_refused |= !refused(&fresh).is_empty();
        assert_eq!(told(&warm, text), told(&fresh, text), "{max_steps} steps");
    }
    assert!(
        some_refused,
        "no limit was low enough for the fresh check to refuse anything"
    );
}

#[test]
fn pub_is_in_the_key_and_the_use_lines_are_not() {
    let marked = |p: &str| format!("pub {B}abbrev {p}f : B\nf = t\n\nabbrev u : B\nu = f\n");
    pair("pub", (&marked(""), &marked("pub ")), "f", "no-match", &[]);
    let (base, defs) = ("from incr.Base use ℕ\n", "from incr.Defs use double\n");
    let u = "\nabbrev u : ℕ → ℕ\nu = double\n";
    let (before, after) = (format!("{base}{defs}{u}"), format!("{defs}{base}{u}"));
    pair("use-lines", (&before, &after), "u", "installed", &[]);
}

/// The marks and the names on an `unfolding` line are part of a declaration's cache key (spec §4.14).
#[test]
fn the_marks_and_what_is_unfolded_are_in_the_key() {
    let marked = |m: &str| format!("{B}{m}f : B\nf = t\n\nabbrev u : B\nu = t\n\nv : B\nv = f\n");
    let says = [("f", "no-match"), ("v", "stale-scope incr.Blocks.f")];
    let texts = (&*marked("abbrev "), &*marked(""));
    pairs("abbrev", texts, &says, &[]);
    let line = |l: &str| format!("{B}f : B\nf = t\n\ng : B\ng = t\n\nu : B\n{l}u = f\n");
    let texts = (&*line("unfolding f\n"), &*line("unfolding f g\n"));
    pair("unfolding", texts, "u", "no-match", &[]);
    // (a block's line is in the key of each definition under it, and what stands between is not)
    let block = |l: &str, u: &str| {
        format!(
            "{B}f : B\nf = t\n\ng : B\ng = t\n\nmod _ where\n  unfolding {l}\n\n  u : B\n  u = {u}\n\n  v : Path B f t\n  v = λ _. t\n"
        )
    };
    let says = [("u", "no-match"), ("v", "no-match")];
    pairs(
        "block-line",
        (&block("f", "f"), &block("g", "f")),
        &says,
        &["v"],
    );
    let says = [("u", "no-match"), ("v", "installed")];
    pairs(
        "block-line-between",
        (&block("f", "f"), &block("f", "g")),
        &says,
        &[],
    );
}

/// Editing an opaque definition's body keeps the cached results of the declarations that only mention it and invalidates
/// those of the declarations that unfold it (spec §4.14).
#[test]
fn an_opaque_definition_s_body_is_read_only_by_what_unfolds_it() {
    let text = |body: &str| {
        format!(
            "data B : Type 0 where\n  t s : B\n\nabbrev Id : B → B → Type 0\nId a b = (i : 𝕀) → B [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
             abbrev k : B → B\nk _ = t\n\nf : B\nf = {body}\n\nabbrev user : B\nuser = f\n\n\
             abbrev same : Id f f\nsame = λ _. f\n\nabbrev opens : Id f t\nunfolding f\nopens = λ _. t\n"
        )
    };
    let says = [
        ("f", "no-match"),
        ("user", "installed"),
        ("same", "installed"),
        ("opens", "stale-body incr.Blocks.f.@unfolding"),
    ];
    pairs("sealed-body", (&text("t"), &text("k s")), &says, &[]);
}

/// Who unfolds a definition with a long `unfolding` line has one read for all that the line opens, at any depth. The definition itself has them one by one.
#[test]
fn one_read_stands_for_all_that_a_long_line_opens() {
    let text = |line: &str, more: &str| {
        let many = String::from_iter((1..70).map(|k| format!("f{k} : B\nf{k} = t\n\n")));
        let names = String::from_iter((0..70).map(|k| format!(" f{k}")));
        format!(
            "{B}g : B\ng = t\n\nf0 : B\n{line}f0 = t\n\n{many}all : B\nunfolding{names}\nall = t\n\n{more}u : Path B g t\nunfolding all\nu = λ _. t\n"
        )
    };
    let (opens, shut) = (text("unfolding g\n", ""), text("", ""));
    let says = [
        ("all", "stale-interface incr.Blocks.@{f0}"),
        ("u", "stale-entails incr.Blocks.@{all}"),
    ];
    pairs("entails", (&opens, &shut), &says, &["u"]);
    let beside = text("unfolding g\n", "v : B\nv = t\n\n");
    pair("entails-beside", (&opens, &beside), "u", "installed", &[]);
    let checked = Cache::new("entails-count").check(&opens);
    let u = checked.group_records.iter().find(|g| g.name == "u");
    let of_symbols = (u.expect("u").reads.iter()).filter(|r| r.name.contains("@{"));
    assert_eq!(of_symbols.count(), 1);
    use antt_elab::incr::Recorder;
    use antt_terms::globals::ItemRef;
    use antt_terms::trace::{Read, ReadKind, Trace};
    let g = &checked.globals;
    let id = |name: &str| g.lookup(&format!("incr.Blocks.{name}")).expect("there");
    let listed = |kind, names: Vec<String>| {
        let read = |name: String| Read::of(ItemRef::Def(id(&format!("@{{{name}}}"))), kind);
        let (rec, reads) = (Recorder::enabled(), names.into_iter().map(read).collect());
        (rec.kernel(checked.table.hashes(g), &Trace { reads })).expect("all is loaded");
        let reads = rec.seal(&["incr.Blocks.@{u}".into()], &checked.table, g);
        Vec::from_iter(reads.iter().map(|r| r.kind))
    };
    assert_eq!(listed(ReadKind::Body, vec!["u".into()]), [Entails]);
    assert!(g.def(id("u.@unfolding")).expect("there").trace.reads.len() < 10);
    // (with one of them not read, the others are listed)
    let some = (0..70).filter(|k| *k != 5).map(|k| format!("f{k}"));
    let some = some.chain(["all".into(), "g".into()]).collect();
    assert_eq!(listed(ReadKind::Interface, some), [Iface; 71]);
}

/// A data type or a record with an `unfold … in` is installed with its constant, and falls with the body that the form looks into.
#[test]
fn a_type_with_an_unfold_in_reads_the_body_that_it_unfolds() {
    let text = |body: &str, other: &str| {
        format!(
            "data B : Type 0 where\n  t s : B\n\ndata Is : B → Type 0 where\n  is : Is t\n\ndata At : Is t → Type 0 where\n\n\
             f : B\nf = {body}\n\nother : B\nother = {other}\n\nto : Is f → Is t\nto x = is\n\n\
             data D : Type 0 where\n  d : At (to (unfold f in is)) → D\n\nrecord R : Type 0 where\n  r : At (to (unfold f in is))\n"
        )
    };
    let kept = [("D", "installed"), ("R", "installed")];
    pairs("form-kept", (&text("t", "t"), &text("t", "s")), &kept, &[]);
    let texts = (&*text("t", "t"), &*text("s", "t"));
    pairs("form-falls", texts, &[], &["D", "R"]);
}

/// An operator's declared fixity: its line is not part of the group's text, so the key hashes it as well.
#[test]
fn a_group_s_fixity_is_in_the_key() {
    let text =
        |f: &str| format!("{B}{f} 6 ◌+◌\n◌+◌ : B → B → B\nx + y = x\n\nu : B\nu = t + t + t\n");
    let says = [("◌+◌", "no-match"), ("u", "no-match")];
    pairs("fixity", (&text("infixl"), &text("infixr")), &says, &[]);
}

/// Whether holes are allowed: only under the option is `h`, which has a hole, admitted on its type alone.
#[test]
fn the_option_that_allows_holes_is_in_the_key() {
    let text = format!("{B}abbrev h : B\nh = ?\n\nabbrev u : B\nu = h\n");
    let cache = Cache::new("holes");
    assert_eq!(refused(&cache.check(&text)), [""; 0]);
    let without = || CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let (warm, fresh) = (cache.check_under(&text, without()), check(&text, without()));
    assert_eq!(said(&warm, "h"), "no-match");
    assert_eq!(told(&warm, &text), told(&fresh, &text));
}

/// The read of their order turns the record down: the key of `u` is as it was.
#[test]
fn definitions_that_change_places_above_a_group_refuse_its_record() {
    let (p, q) = ("abbrev p : B\np = t\n\n", "abbrev q : B\nq = t\n\n");
    let u = "abbrev u : Id B p q\nu = refl\n";
    let stale = |a: &str, b: &str| format!("stale-standing incr.Blocks.{a} incr.Blocks.{b}");
    let (before, after) = (format!("{B}{p}{q}{u}"), format!("{B}{q}{p}{u}"));
    pair("order", (&before, &after), "u", &stale("p", "q"), &[]);
    let d = |n: &str| format!("abbrev {n} : B\n{n} = t\n\n");
    let x = "abbrev x : Id B a c\nx = refl\n\n";
    let before = format!("{B}{}{}{x}{}", d("a"), d("c"), d("d"));
    let after = format!("{B}{}{}{}{x}", d("c"), d("d"), d("a"));
    pair("order-back", (&before, &after), "x", &stale("a", "c"), &[]);
    let c = "abbrev c : Id B a b\nc = refl\n\n";
    let before = format!("{B}{}{}{c}{}{}", d("a"), d("b"), d("d"), d("e"));
    let after = format!("{B}{}{}{}{}{c}", d("b"), d("a"), d("e"), d("d"));
    pair("order-last", (&before, &after), "c", &stale("a", "b"), &[]);
}

/// Source 1. The hash of a name's row holds its type and its implicit arguments, for a definition and for
/// a constructor.
#[test]
fn a_name_that_scoping_resolved_is_a_scope_read() {
    let ty = |k: &str| format!("{B}{k}\n\nabbrev u : B\nu = k\n");
    let (before, after) = (ty("abbrev k : B\nk = t"), ty("abbrev k : B → B\nk x = x"));
    pair(
        "scope",
        (&before, &after),
        "u",
        "stale-scope incr.Blocks.k",
        &["u"],
    );
    let def = |a: &str, l: &str| {
        format!("{B}abbrev k : {a} → Id B a t → B\nk {l} = t\n\nabbrev w : B\nw = k refl\n")
    };
    pair(
        "definition-implicit",
        (&def("{a : B}", "p"), &def("(a : B)", "a p")),
        "w",
        "stale-scope incr.Blocks.k",
        &["w"],
    );
    let named = |a: &str| {
        format!(
            "{B}abbrev k : {{{a} : B}} → Id B {a} {a} → B\nk p = t\n\nabbrev u : B\nu = k {{a = t}} refl\n"
        )
    };
    let says = "stale-scope incr.Blocks.k";
    pair(
        "implicit-name",
        (&named("a"), &named("b")),
        "u",
        says,
        &["u"],
    );
    let block = |above: &str| {
        format!(
            "{B}{above}mod _ (k : B) where\n  abbrev f : B\n  f = k\n\nabbrev below : B\nbelow = f t\n"
        )
    };
    let above = "mod _ (j : B) where\n  abbrev other : B\n  other = j\n\n";
    let says = "stale-scope incr.Blocks.f";
    pair(
        "row-block-number",
        (&block(""), &block(above)),
        "below",
        says,
        &[],
    );
    let con = |a: &str| {
        format!("{B}data D : Type 0 where\n  c : {a} → Id B a t → D\n\nabbrev w : D\nw = c refl\n")
    };
    pair(
        "constructor-implicit",
        (&con("{a : B}"), &con("(a : B)")),
        "w",
        "stale-scope incr.Blocks.D incr.Blocks.c",
        &["w"],
    );
}

/// Sources 2 and 3, the kernel's traces: the type of `f`, and the body of `g`, which `u` does not
/// name and meets by unfolding `f`.
#[test]
fn what_the_kernel_went_through_is_an_interface_read_or_a_body_read() {
    let text = |g: &str, f: &str| {
        format!("{B}abbrev g : B → B\ng x = {g}\n\n{f}\n\nabbrev u : Id B (f t) t\nu = refl\n")
    };
    let before = text("x", "abbrev f : B → B\nf x = g x");
    let after = text("x", "abbrev f : B → B → B\nf x y = g x");
    a_read(
        "interface",
        (&before, &after),
        "u",
        (Iface, "incr.Blocks.f"),
    );
    let after = text("t", "abbrev f : B → B\nf x = g x");
    pair(
        "body",
        (&before, &after),
        "u",
        "stale-body incr.Blocks.g",
        &[],
    );
}

/// The kernel's reads of a data declaration and of a record, which `u` does not name. Installed on
/// trust, the old `u` would be an item that the kernel refuses. (`k` and `r` name them: source 1.)
#[test]
fn a_declaration_that_the_kernel_went_through_is_an_interface_read() {
    let data = |l: &str| {
        format!(
            "data D : Type {l} where\n  c : D\n\nabbrev k : D\nk = c\n\nabbrev u : Id _ k k\nu = refl\n"
        )
    };
    let says = [
        ("k", "stale-scope incr.Blocks.D"),
        ("u", "stale-interface incr.Blocks.D"),
    ];
    pairs("data-level", (&data("0"), &data("1")), &says, &[]);
    let record = |l: &str| {
        format!(
            "{B}record R : Type {l} where\n  f : B\n\nabbrev r : R\nr = record {{ f = t }}\n\nabbrev u : Id _ r r\nu = refl\n"
        )
    };
    let says = [
        ("r", "stale-scope incr.Blocks.R"),
        ("u", "stale-interface incr.Blocks.R"),
    ];
    pairs("record-level", (&record("0"), &record("1")), &says, &[]);
}

/// Source 4, a table row reached from a kernel id: scoping does not resolve `.f`; the elaborator finds
/// its row from the type of `r`. The kernel gives `f` one type in both texts: only the row differs.
#[test]
fn a_field_s_row_met_by_a_projection_is_a_scope_read() {
    let text = |a: &str| {
        format!(
            "{B}record R : Type 0 where\n  f : {a} → Id B a t → B\n\nabbrev w : R → B\nw r = r.f refl\n"
        )
    };
    let (before, after) = (text("{a : B}"), text("(a : B)"));
    pair(
        "row",
        (&before, &after),
        "w",
        "stale-scope incr.Blocks.R.f",
        &["w"],
    );
    let named = |a: &str| {
        format!(
            "{B}record R : Type 0 where\n  f : {{{a} : B}} → Id B {a} t → B\n\nabbrev w : R → B\nw r = r.f {{a = t}} refl\n"
        )
    };
    // (A renamed variable moves the record's own hash too, since the cache's hashes cover bound names, and the record's row
    // is judged first. The field's row is stale by itself.)
    let texts = (&*named("a"), &*named("b"));
    pair("row-name", texts, "w", "stale-scope incr.Blocks.R", &["w"]);
    a_read("row-name-alone", texts, "w", (Scope, "incr.Blocks.R.f"));
}

/// Source 4, the rows behind an answer of the clause compiler's directory: a constructor that the group
/// never names. `g1` meets `wmk` through the sort that it splits on, `g2` meets `mk` through a value in
/// an index. The kernel gives the constructor one type in both texts: only its row differs.
#[test]
fn a_constructor_s_row_met_through_the_clause_compiler_s_directory_is_a_scope_read() {
    let data = |mk: &str, wmk: &str| {
        format!(
            "data B : Type 0 where\n  t : B\n  f : B\n\ndata P : B → Type 0 where\n  pt : P t\n\ndata D : Type 0 where\n  a : D\n  mk : {mk} → P n → D\n\ndata W : B → Type 0 where\n  wa : W t\n  wmk : {wmk} → P n → W f\n\n"
        )
    };
    let g1 = |wmk: &str| format!("{}abbrev g1 : W t → B\ng1 wa = t\n", data("{n : B}", wmk));
    a_read(
        "directory-sort",
        (&g1("{n : B}"), &g1("(n : B)")),
        "g1",
        (Scope, "incr.Blocks.W incr.Blocks.wmk"),
    );
    let g2 = |mk: &str, at: &str| {
        format!(
            "{}data X : D → Type 0 where\n  xmk : X ({at})\n\nabbrev g2 : (d : D) → X d → B\ng2 _ xmk = t\n",
            data(mk, "{n : B}")
        )
    };
    a_read(
        "directory-index",
        (&g2("{n : B}", "mk pt"), &g2("(n : B)", "mk t pt")),
        "g2",
        (Scope, "incr.Blocks.D incr.Blocks.mk"),
    );
}

/// Source 4, a definition whose type and body the elaborator reads itself: to see that a constructor ends
/// in a path, it reads what `◌≡◌` is. (Nothing determines `{u : Unit}`, so the second `◌≡◌` is not
/// admitted: the interface read is stale because the item is gone.)
#[test]
fn a_definition_that_the_elaborator_looks_into_is_an_interface_read_and_a_body_read() {
    let text = |ty: &str, ends: &str| {
        format!(
            "infix 4 ◌≡◌\nabbrev ◌≡◌ : {ty} → A → A → Type 0\n◌≡◌ {{A = A}} a b = (i : 𝕀) → A [ {ends} ]\n\ndata Q (A : Type 0) : Type 0 where\n  cls : A → Q A\n  eq : (a b : A) → cls a ≡ cls b\n"
        )
    };
    let before = text("{A : Type 0}", "i = 0 ↦ a | i = 1 ↦ b");
    let after = text("{A : Type 0} {u : Unit}", "i = 0 ↦ a | i = 1 ↦ b");
    judged(
        "definition",
        (&before, &after),
        "Q",
        (Iface, "incr.Blocks.◌≡◌"),
        Some(false),
    );
    let after = text("{A : Type 0}", "i = 0 ↦ b | i = 1 ↦ a");
    a_read(
        "definition-body",
