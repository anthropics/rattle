









































                    .collect(),
                    .take_while(|l| !l.is_empty())
                "?{level}{}",
                "after a minute of computing the stopwatch shows {:?}",
                (rest.lines().map(str::trim))
                met.iter().position(|it| *it == name).expect("met")
                wall.elapsed() < std::time::Duration::from_secs(60),
                watch.elapsed()
            "[needs a calm machine] a sleep of 300 ms counted as {asleep:?}"
            (Some(then), Some(now)) => now.saturating_sub(then),
            )
            );
            );
            .and_then(|(_, rest)| rest.split_once('`'))
            .chars()
            .count();
            .map(|(told, _)| vec![told]);
            .take_while(char::is_ascii_digit)
            _ => self.wall.elapsed(),
            asleep < some * 5,
            assert!(
            format!("{before}replace that `_` {rest}")
            let (_, rest) = words.split_once(several)?;
            let rest = rest.split_once(' ').expect("words follow").1;
            met.extend((!met.contains(&name)).then_some(name));
            out += &format!(
            out += &format!("?{name}");
            Some(
            used: used_so_far(),
            wall: std::time::Instant::now(),
            x = std::hint::black_box(x.wrapping_mul(31).wrapping_add(7));
        "abbrev honest {ℓ} : {B : Type ℓ} → B → B → B\nhonest x y = x\n\nabbrev liar {ℓ} : {B : Type ℓ} → B → B → B\nliar x y = y\n\n"
        "feels_the_bytes" if limits.max_bytes < Limits::DEFAULT_MAX_BYTES => Some(Limit::Bytes),
        "feels_the_stack" if limits.max_steps < Limits::DEFAULT_MAX_STEPS => Some(Limit::Stack),
        "feels_the_steps" if limits.max_steps < Limits::DEFAULT_MAX_STEPS => Some(Limit::Steps),
        "without the record of what was judged, and with it"
        "{some:?} of work on a large stack counted as {charged:?}"
        ("write the case `", "write the cases:\n"),
        ("write the clause `", "write the clauses:\n"),
        (out, watch.elapsed())
        (self.type_of(name, antt_terms::StackBudget::UNLIMITED)).ok()
        );
        ..Default::default()
        .collect()
        .collect()
        .collect();
        .filter(|m| m.name.starts_with(&prefix))
        .map(|leaf| crate::session::entry::GuestUse::new(leaf.path, leaf.rooted, leaf.brings))
        .map(|m| format!("{}.", m.name).into())
        .map(|t| t.strip_suffix('…').map_or(t.clone(), String::from))
        .ok_or_else(unknown)?;
        .or_else(|| c.globals.lookup(name))
        _ => None,
        antt_text::refusal::Refusal::new(antt_terms::ErrorKind::UnknownDefinition, what)
        applied: line.applied,
        assert!(
        at: crate::span::Handle(2).into(),
        beneath,
        charged >= some,
        crate::plugin::use_tree_at(tree, at, antt_terms::StackBudget::UNLIMITED).expect("a tree")
        dir.join("T.antt")
        edits::copy_dir(dir, &behind);
        form: line.form,
        if digits == 0 {
        let (name, more) = after.split_at(level.len() + digits);
        let (watch, wall) = (OnCpu::start(), std::time::Instant::now());
        let _ = std::fs::remove_file(record);
        let asleep = watch.elapsed();
        let at = crate::span::Span::new(0, tree.len());
        let digits = after[level.len()..]
        let dir = std::env::temp_dir().join(format!("antt-elab-scratch-{}", std::process::id()));
        let level = if after.starts_with('ℓ') { "ℓ" } else { "" };
        let mut x = 1u64;
        let one = (words.split_once(one))
        let out = f(stack);
        let project = r#"{"name": "scratch", "src": "."}"#;
        let root = format!("{}.antt", crate::project::ROOT_FILE);
        let several = || {
        let watch = OnCpu::start();
        let watch = OnCpu::start();
        let what = format!("no admitted definition named `{kname}`");
        LIES.set(None);
        LIES.set(Some(Lies::Everywhere));
        LIES.set(Some(Lies::InForms));
        LIES.set(Some(Lies::InTheClauseCheck));
        match (self.used, used_so_far()) {
        None => words,
        OnCpu {
        one.or_else(several)
        out += before;
        path: line.path,
        path: name.split('.').map(nm).collect(),
        prefix: prefix.into(),
        public: line.public,
        rename: line.rename,
        rename: rename.map(nm),
        rest = more;
        run(behind),
        Some((before, rest)) => {
        std::fs::create_dir_all(&dir).expect("a folder");
        std::fs::write(dir.join(crate::project::PROJECT_FILE), project).expect("a project file");
        std::fs::write(dir.join(root), "mod T\n").expect("the root module");
        std::thread::sleep(std::time::Duration::from_millis(300));
        TheDoorLies
        TheDoorLies
        TheDoorLies
        unfoldable: line.unfoldable,
        while watch.elapsed() < some {
        with_the_record,
        }
        }
        }
        }
        }
        } else {
        };
    "\
    "i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest {0} {B = B} (e.0 a) b)) true";
    () => {
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
    (told_to_write_whole(words).into_iter())
    (trees.iter().flat_map(read))
    );
    );
    .find_map(|(one, several)| {
    .into_iter()
    .unwrap_or_default();
    /// [`crate::session::Checked::type_of`] for tests whose types are shallow: it probes no stack, and
    /// Computes until a stopwatch started here shows `some`.
    /// gives `None` for a name that nothing admitted bears.
    /// Processor time used by threads this thread started through [`with_large_stack`] and waited for.
    [crate::judged::Of::Plain, crate::judged::Of::WithHoles].map(|of| dir.join(of.file()))
    ]
    assert!(
    assert_eq!(
    behind.push("-behind");
    c: &crate::session::LibraryChecked,
    crate::elab::error::ElabErrorKind::KernelRejected(antt_terms::ErrorKind::BoundaryMismatch);
    crate::plugin::BuiltUse {
    dir: &std::path::Path,
    f: impl FnOnce(antt_terms::StackBudget) -> T + Send + 'static,
    fn drop(&mut self) {
    fn work_for(some: std::time::Duration) {
    for record in records_in(dir) {
    format!("{}.{name}", crate::session::TEXT_MODULE)
    GuestItem::new(Brings::Item {
    honest_and_liar!(),
    if dir.is_dir() {
    if used_so_far().is_some() {
    let (mut out, mut met, mut rest) = (String::new(), Vec::new(), said);
    let (out, used) = antt_terms::with_large_stack(move |stack| {
    let _ = std::fs::remove_dir_all(&behind);
    let all = (usize::MAX, u64::MAX, crate::session::Cut::Measured);
    let behind = std::path::PathBuf::from(behind);
    let beneath = (c.modules.iter())
    let charged = watch.elapsed();
    let d = (c.globals.lookup(&kname))
    let home = antt_text::show::Home {
    let kname = format!("{module}.{name}");
    let line = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    let mut behind = dir.as_os_str().to_owned();
    let nanos = line.split_whitespace().next()?.parse().ok()?;
    let prefix = format!("{module}.");
    let read = crate::session::normal_form_of(&c.globals, reader, d, all, None);
    let read = |tree: &&str| {
    let reader = crate::session::Reader::At(&home);
    let some = std::time::Duration::from_millis(20);
    let told: Vec<&str> = [
    let unknown = || {
    let watch = OnCpu::start();
    let with_the_record = run(dir.to_path_buf());
    let words = words.to_string();
    limits: antt_terms::store::Limits,
    match name {
    match words.split_once("replace the `_` at ") {
    module: &str,
    name: &str,
    name: &str,
    Ok(read.ok_or_else(unknown)??.text)
    ON_ITS_BEHALF.set(ON_ITS_BEHALF.get() + used);
    out
    out + rest
    PATH.get_or_init(|| {
    pub(crate) fn elapsed(&self) -> std::time::Duration {
    pub(crate) fn here() -> Self {
    pub(crate) fn in_forms() -> Self {
    pub(crate) fn in_the_clause_check() -> Self {
    pub(crate) fn start() -> Self {
    pub(crate) fn ty(&self, name: &str) -> Option<String> {
    run: impl Fn(std::path::PathBuf) -> R,
    Some(std::time::Duration::from_nanos(nanos) + ON_ITS_BEHALF.get())
    static ON_ITS_BEHALF: std::cell::Cell<std::time::Duration> = const { std::cell::Cell::new(std::time::Duration::ZERO) };
    static PATH: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
    told.into_iter().map(String::from).collect()
    use antt_terms::store::Limits;
    use crate::elab::error::Limit;
    use crate::names::Name;
    use crate::session::entry::{Brings, GuestItem};
    used: Option<std::time::Duration>,
    wall: std::time::Instant,
    while let Some((before, after)) = rest.split_once('?') {
    with_large_stack(move |_| work_for(some));
    with_the_record
    without_the_record(&behind);
    work_for(some);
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
    })
    })
    })
    });
    };
    };
    };
    };
"
#[path = "../../../antt/tests/common/tree.rs"]
#[path = "../../tests/common/internal.rs"]
#[path = "../../tests/common/sexp.rs"]
#[test]
) -> Option<crate::elab::error::Limit> {
) -> R {
) -> Result<String, antt_text::refusal::Refusal> {
) -> T {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Unit tests of the front end's phases.
///
/// # Panics
/// (`BoundaryMismatch`, [`KERNELS_WORDS`]). These declarations go before the text.
/// [`antt_terms::with_large_stack`], for work that a stopwatch on the calling thread times.
/// `-behind` after it, from which the record is removed ([`without_the_record`]), so that every module is visited and its checked file is judged. The two must give the same, which is
/// `words` without the place of a `_` that its advice names: "that `_`" for "the `_` at 3:4".
/// A `use` line as a plug-in states it with a module that it builds: `line`, but for its place.
/// A path for a text that a test holds in memory and hands to something that takes a FILE: `T.antt` in a folder of
/// A stopwatch for tests that bound what a piece of work costs. It counts the processor time the
/// After [`KERNEL_ONLY_PRE`]: the faces of a system `[ … ]` at `[ i = 0 ] → Bool`. Both are `true`, so
/// After [`KERNEL_ONLY_PRE`]: the identity at any type of `Type 0`, which holds such text.
/// An item of a host's `open`, with no place of its own, by [`nm`] of each name of its path.
/// build. `name` is as written in the module, or a kernel name as printed, `base.Data.Nat.two`. It runs the evaluator: call it on the session's own thread.
/// calling thread has used (Linux: the first number of `/proc/thread-self/schedstat`, nanoseconds,
/// For the tests that hold open a road from some text to the kernel: text that only the kernel refuses. The two components of a `vin` must agree
/// handed back. For a test that holds what a run says of a module's checked file after this or that edit.
/// How the kernel's refusal of [`KERNEL_ONLY_FACE`] begins.
/// If it is neither.
/// is told whole, `f zero i = elim i [ ]`, is given whole.
/// Makes `run`, a check over a cache directory, twice: over `dir`, which keeps its record of what was judged; and over a copy of `dir` as it lay before that, of the same name with
/// module `scratch.T` ([`crate::session::resolver_for`]). No file stands at the path.
/// module, with no table at hand. For a test that asks whether an item of such a session still computes, after a load from the cache or a plug-in's
/// Neither is a module's file.
/// next run would not come to what such a test is about.
/// on its behalf; work on any other thread is NOT counted. Unlike the wall clock it stands still
/// record: how a checked file is judged by its reads, found out as damaged, left unopened, or loaded by need. With a record, a root that reaches nothing that has changed is not visited, so the
/// Removes the records of what was judged from the cache directory `dir`, both of them ([`records_in`]): a run under `--allow-holes` goes by either. For a test of the road behind the
/// runs the check: inside the closure given to `with_large_stack` when the test uses one.
/// span can read as zero. Where the file does not exist the stopwatch reads the wall clock.
/// spent waiting. One that stood still would make every bound in seconds pass.
/// Test hook: a run of `feels_the_bytes` counts as stopped by every byte budget below the default, and one of `feels_the_stack` or `feels_the_steps` as stopped at that limit under every step limit below the default.
/// the first of two faces that overlap: evaluation and reading back lose that text.
/// The kernel name of the item `name` of a text that [`crate::session::check_file`] checks.
/// The kind of the kernel's refusal of [`KERNEL_ONLY_FACE`]. The elaborator's own refusal of a `vin` is a plain `BoundaryMismatch`, which prints alike.
/// The leaves of the `use` trees `trees`, read by [`crate::plugin::use_tree_at`], for a test to lend with a term. They have no places in any text.
/// The name that `text` spells in antt's own notation, or else the atom of those characters (`in`): what a test hands a door that takes a name.
/// The same, each as it is told: `f zero = …`, `b ↦ …`. One is told in the sentence, several on a line each.
/// The stopwatch counts work done on the calling thread and on a large stack for it, and not time
/// they agree. The second holds the text that the kernel refuses, and a system's value keeps only
/// this process's own that holds the one-line project file and a root `Lib.antt` that says `mod T`, so the text is the
/// Two definitions, of which the kernel is handed the second for the first while a [`TheDoorLies`] lives.
/// up to a millisecond or so behind), and what threads started through [`with_large_stack`] used
/// What a refusal for missing cases says to write, read off `words`, which are its advice or hold it: each clause or case up to its `…`, as `f zero = ` or `b ↦ `. One that
/// What the admitted definition `name` of `module` computes to in `c`, the session of a library's check: its β-normal form, printed plainly for a reader of that
/// where its dimension is 0. Those of `vin j a (honest (e.0 a) b)` do, but not in what the kernel is handed under a [`TheDoorLies`]
/// Where the two records of what was judged lie in the cache directory `dir` (`crate::judged`): that of the runs without `--allow-holes`, and that of the runs under it.
/// while a thread waits its turn on a busy machine. Time tens of milliseconds or more: a shorter
/// While a value of this type lives, the kernel is handed the text's `liar` for its `honest` ([`HONEST_AND_LIAR`]). Create it on the thread that
/// With the blanks `?7` and `?ℓ7` numbered from 0 as they first appear: no rule says which number a blank has.
abbrev ko : {X : Type 0} → ((A B : Type 0) (e : KoEqv A B) (j : 𝕀) → A → B → V j A B e) → X → X
abbrev KoContr : (C : Type 0) → Type 0
abbrev KoEqv : (A B : Type 0) → Type 0
abbrev KoFib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev KoPath : (A : Type 0) → A → A → Type 0
fn the_stopwatch_counts_work_and_not_waiting() {
fn used_so_far() -> Option<std::time::Duration> {
impl crate::session::Checked {
impl Drop for TheDoorLies {
impl OnCpu {
impl TheDoorLies {
ko p x = x
KoContr C = (c : C) × ((x : C) → KoPath C x c)
KoEqv A B = (f : A → B) × ((b : B) → KoContr (KoFib A B f b))
KoFib A B f b = (a : A) × KoPath B (f a) b
KoPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
macro_rules! honest_and_liar {
mod a_blank_left_open;
mod a_hosts_handle;
mod a_lying_table_of_calls;
mod abstract_nf;
mod advice;
mod afar;
mod apart;
mod applied_modules;
mod ascription_as_a_let;
mod assumption;
mod at_a_dimension;
mod attack_priv;
mod axioms;
mod below;
mod blanks_bound_once;
mod blanks_shown;
mod block_use;
mod blocks_cache;
mod blocks_header;
mod blocks_made;
mod blocks_parts;
mod blocks_prints;
mod blocks_scope;
mod blocks_words;
mod build;
mod built_items;
mod by_need;
mod call_task;
mod carried;
mod cc;
mod cells;
mod chains;
mod checked_file;
mod clauses_checked;
mod closing;
mod computed_goals;
mod content_hash;
mod core_normal_forms;
mod core_refusals;
mod cubical_through_the_builder;
mod cut_texts;
mod deep;
mod derived;
mod determined;
mod display_counts_nothing;
mod dropped_text;
mod edits;
mod elab;
mod elim_as_written;
mod entry;
mod extent;
mod faults;
mod filled;
mod fillings;
mod fixity;
mod from_use;
mod generated_names;
mod goals_at_a_limit;
mod goals_of_a_nest;
mod growth;
mod grw;
mod habits;
mod handed_to_threads;
mod header;
mod hidden_in_a_call;
mod hlevel;
mod holes;
mod ide;
mod identity;
mod implicits;
mod instance_binders;
mod instances;
mod interfaces;
mod internal;
mod keeps_imports;
mod kept_as_put;
mod kernel_refusals;
mod kinds;
mod last_comparison;
mod late_names;
mod layout;
mod lets_in_goals;
mod level_bounds;
mod levels_at_holes;
mod levels_from_a_host;
mod lex;
mod like_a_constructor;
mod long_forms_through_a_let;
mod lower;
mod matches_refusals;
mod matches_words;
mod matches_words_of_texts;
mod matter;
mod matter_cubical;
mod matter_decl;
mod matter_elim;
mod matter_fixity;
mod matter_front;
mod matter_late;
mod matter_matches;
mod matter_scope;
mod matter_session;
mod matter_small;
mod matter_syntax;
mod matter_tactic;
mod matter_term;
mod message;
mod metas;
mod modules;
mod mounts;
mod names;
mod names_asked;
mod narrowing;
mod native_children;
mod native_key;
mod native_warnings;
mod newcomer;
mod numbered_fields;
mod obligations_text;
mod on_trust;
mod open_by_type;
mod opened_fields;
mod parse;
mod pattern_abbrev;
mod pattern_at_an_open_type;
mod patterns_read;
mod place;
mod plugin;
mod plugin_looks;
mod plugin_tree;
mod plugin_uses;
mod prim_path;
mod print;
mod printed_beside_a_check;
mod printed_blanks;
mod prints_by_need;
mod progress;
mod prose;
mod qualified_operators;
mod read_again;
mod read_back_whole;
mod record_update;
mod records_shown_as_variables;
mod refused;
mod reify;
mod rows_of_calls;
mod ruleset;
mod rw;
mod rw_list;
mod scope;
mod search;
mod search_bundles;
mod search_closure;
mod search_congruence;
mod search_empty_type;
mod search_every_premise;
mod search_forward;
mod search_parts;
mod search_rewriting;
mod search_set_cost;
mod sexp;
mod shapes;
mod shared_read_back;
mod shown;
mod shown_by_the_stated_lines;
mod shown_calls;
mod simp;
mod simp_iff;
mod skipped_for_anothers_sake;
mod smoke;
mod standing;
mod stretches;
mod supposed_lines;
mod system_as_a_type;
mod tactics;
mod term_names;
mod terms_as_data;
mod terms_that_wait;
mod the_builder_against_a_text;
mod the_elaborators_own_work;
mod the_universe_a_solution_owes;
mod the_walk;
mod tickets;
mod tree;
mod twin;
mod twin_prints;
mod unfold_in;
mod unfolding_blocks;
mod unfolding_help;
mod unify;
mod unlike;
mod unused;
mod visibility;
mod words;
pub(crate) const HONEST_AND_LIAR: &str = honest_and_liar!();
pub(crate) const KERNEL_ONLY_FACE: &str =
pub(crate) const KERNEL_ONLY_ID: &str = "ko (λ A B e j a b. vin j a (honest (e.0 a) b))";
pub(crate) const KERNEL_ONLY_PRE: &str = concat!(
pub(crate) const KERNELS_KIND: crate::elab::error::ElabErrorKind =
pub(crate) const KERNELS_WORDS: &str = "vin: under r = 0 the B-component differs";
pub(crate) fn computes_to(
pub(crate) fn feels(
pub(crate) fn guest_item(name: &str, rename: Option<&str>) -> crate::session::entry::GuestItem {
pub(crate) fn leaves(trees: &[&str]) -> Vec<crate::session::entry::GuestUse> {
pub(crate) fn nm(text: &str) -> crate::names::Name {
pub(crate) fn on_both_roads<R: PartialEq + std::fmt::Debug>(
pub(crate) fn own(name: &str) -> String {
pub(crate) fn records_in(dir: &std::path::Path) -> [std::path::PathBuf; 2] {
pub(crate) fn renumbered(said: &str) -> String {
pub(crate) fn scratch_path() -> &'static std::path::Path {
pub(crate) fn stated_use(line: crate::session::entry::UseLine) -> crate::plugin::BuiltUse {
pub(crate) fn told_to_write(words: &str) -> Vec<String> {
pub(crate) fn told_to_write_whole(words: &str) -> Vec<String> {
pub(crate) fn with_large_stack<T: Send + 'static>(
pub(crate) fn without_the_place(words: impl ToString) -> String {
pub(crate) fn without_the_record(dir: &std::path::Path) {
pub(crate) mod clauses_depth;
pub(crate) struct OnCpu {
pub(crate) struct TheDoorLies;
thread_local! {
use crate::session::hooks::{LIES, Lies};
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
