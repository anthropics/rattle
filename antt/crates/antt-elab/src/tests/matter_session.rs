// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings that `session.rs` itself makes, each on a real text: what a Rust caller gets, field by field. (These rows hold the words too: only a test that spells a finding's sentence keeps
//! its wording from changing unnoticed. Nothing but these rows reads a field that no word prints. Those that no text is known to reach have their words pinned in `matter/tests.rs`.)

use crate::message::Since;
use crate::session::{CheckOptions, Checked, check_file_with};
use serde_json::Value;

/// The numbers and the truth values, each with a proof that it is a set; a second proof of that for the numbers, of which antt knows nothing; and a function that passes a proof on and
/// takes a type that nothing determines.
const BASE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev nset : Prim.IsSet ℕ\nnset = hlevel\n\ndata Bool : Type 0 where\n  true false : Bool\n\nabbrev bset : Prim.IsSet Bool\nbset = hlevel\n\naxiom other : Prim.IsSet ℕ\n\nabbrev by : (A : Type 0) → Prim.IsSet ℕ → Prim.IsSet ℕ\nby A h = h\n\n";

fn check(src: String, max_steps: Option<u64>) -> Checked {
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let limits = max_steps.map_or(limits, |most| limits.with_max_steps(most));
        check_file_with(&src, CheckOptions::under(limits))
    })
}

/// An error's `matter` as the report writes it ([`crate::report::matter_json`]), made short, for a row that can be read. A name is its spelling, and `spelled = whole` if it has a whole
/// name, which then begins with its module's; a place is the text that stands there; a reason, whose data has tests of its own, is the number of its clauses.
fn short(e: &crate::elab::error::ElabError, src: &str) -> Value {
    fn walk(value: Value) -> Value {
        match value {
            Value::Object(name) if name.contains_key("spelled") => {
                assert!(!name.contains_key("out_of_reach"), "{name:?}");
                match (&name["spelled"], name.get("whole"), name.get("module")) {
                    (spelled, None, None) => spelled.clone(),
                    (
                        Value::String(spelled),
                        Some(Value::String(whole)),
                        Some(Value::String(module)),
                    ) => {
                        assert!(whole.starts_with(&format!("{module}.")), "{name:?}");
                        format!("{spelled} = {whole}").into()
                    }
                    other => panic!("{other:?}"),
                }
            }
            Value::Object(fields) => (fields.into_iter())
                .map(|(key, field)| match (&*key, field) {
                    ("reason", Value::Array(clauses)) => (key, clauses.len().into()),
                    (_, field) => (key, walk(field)),
                })
                .collect::<serde_json::Map<_, _>>()
                .into(),
            Value::Array(items) => items.into_iter().map(walk).collect(),
            other => other,
        }
    }
    let mut o = serde_json::json!({});
    crate::report::matter_json(&mut o, &e.message, &|at| {
        src[at.start as usize..at.end as usize].into()
    });
    walk(o["matter"].take())
}

/// An error's `matter` as the report writes it ([`crate::report::matter_json`]), whole but for its places, each of which is `null`: for the tests of other files too.
pub(super) fn matter_of(e: &crate::elab::error::ElabError) -> String {
    let mut o = serde_json::json!({});
    crate::report::matter_json(&mut o, &e.message, &|_| serde_json::Value::Null);
    assert_eq!(e.message.since(), Since::Whole, "{}", e.words());
    o["matter"].take().to_string()
}

/// Each row: a text, which stands after [`BASE`]; the declaration that carries the error; the text at the error's place; its words, whole; the matter of its first error, EVERY FIELD
/// ([`short`]). In the order of the codes.
const ROWS: &[(&str, &str, &str, &str, &str)] = &[
    (
        "ruleset Good = (nset, bset)\n\nruleset BackSet = (← Good)\n",
        "BackSet",
        "Good",
        "`←` marks one equation, and `Good` is a set; mark its members where it is declared",
        r#"{"code":"back-on-a-set-in-a-ruleset","set":"Good"}"#,
    ),
    // (what was not admitted is the data type: a constructor is no declaration)
    (
        "data Bad : Type 0 where\n  bad : zero → Bad\n\nruleset OnBadCon = (bad)\n",
        "OnBadCon",
        "bad",
        "the data type of constructor `bad` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked",
        r#"{"code":"data-type-of-a-constructor-not-admitted","constructor":"bad","data_type":"Bad","one_of_several":false}"#,
    ),
    // (the way back is direct, and by the type's own name)
    (
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : (a : U) → (El a → U) → U\n\n  El : U → Type 0\n  El nat = ℕ\n  El (pi a b) = (x : El a) → El (b x)\n",
        "U",
        "El",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U`: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        r#"{"closed_by":null,"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":[]}"#,
    ),
    // (through a second function, which names a constructor alone)
    (
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Aux n\n\n  Aux : ℕ → Type 0\n  Aux n = Prim.IsSet (Prim.Path _ nat nat)\n",
        "U",
        "El",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U` through `Aux`, `Aux` naming `nat` — inside this block `U`'s constructor, whatever else bears the name: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        r#"{"closed_by":{"constructor":"nat","named_by":"Aux = scratch.T.Aux"},"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":["Aux = scratch.T.Aux"]}"#,
    ),
    // (through two, in the order of the way)
    (
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Aux n\n\n  Aux : ℕ → Type 0\n  Aux n = Aux2 n\n\n  Aux2 : ℕ → Type 0\n  Aux2 n = Prim.IsSet U\n",
        "U",
        "El",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U` through `Aux`, `Aux2`: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        r#"{"closed_by":null,"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":["Aux = scratch.T.Aux","Aux2 = scratch.T.Aux2"]}"#,
    ),
    // (directly, with a constructor named: no member stands between, and it is the function that names it)
    (
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Prim.IsSet (Prim.Path _ nat nat)\n",
        "U",
        "El",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U`, `El` naming `nat` — inside this block `U`'s constructor, whatever else bears the name: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        r#"{"closed_by":{"constructor":"nat","named_by":"El = scratch.T.El"},"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":[]}"#,
    ),
    (
        "abbrev mutual\n  data Tree : Type 0 where\n    leaf : Tree\n\n  double : ℕ → ℕ\n  double n = n\n",
        "double",
        "double",
        "a `mutual` block holds data declarations only (one kernel signature) or definitions only (mutually recursive functions), not both; this block's data declarations mention none of its functions, so move them out, into a block of their own ahead of this one",
        r#"{"code":"mutual-block-of-data-and-definitions","first_function":"double = scratch.T.double"}"#,
    ),
    // (one function that it mentions, and what that one uses)
    (
        "abbrev mutual\n  data E : Type 0 where\n    mk : (n : ℕ) → IsE n → E\n\n  IsE : ℕ → Type 0\n  IsE n = Help n\n\n  Help : ℕ → Type 0\n  Help n = ℕ\n",
        "E",
        "IsE",
        "the data declaration `E` mentions the function `IsE` of the same `mutual` block, and no signature, right-hand side or `where` block of it, or of anything it uses, mentions `E` — so the data type and the function are not defined through each other, and the block only needs splitting in order: declare `IsE`, `Help` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        r#"{"before":["IsE = scratch.T.IsE","Help = scratch.T.Help"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["IsE = scratch.T.IsE"]}"#,
    ),
    // (one function that it mentions, which uses no other)
    (
        "abbrev mutual\n  data E : Type 0 where\n    mk : (n : ℕ) → IsE n → E\n\n  IsE : ℕ → Type 0\n  IsE n = ℕ\n",
        "E",
        "IsE",
        "the data declaration `E` mentions the function `IsE` of the same `mutual` block, and no signature, right-hand side or `where` block of it, or of anything it uses, mentions `E` — so the data type and the function are not defined through each other, and the block only needs splitting in order: declare `IsE` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        r#"{"before":["IsE = scratch.T.IsE"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["IsE = scratch.T.IsE"]}"#,
    ),
    // (two)
    (
        "abbrev mutual\n  data E : Type 0 where\n    mk : P zero → Q zero → E\n\n  P : ℕ → Type 0\n  P n = ℕ\n\n  Q : ℕ → Type 0\n  Q n = ℕ\n",
        "E",
        "P",
        "the data declaration `E` mentions the functions `P`, `Q` of the same `mutual` block, and no signature, right-hand side or `where` block of them, or of anything they use, mentions `E` — so the data type and the functions are not defined through each other, and the block only needs splitting in order: declare `P`, `Q` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        r#"{"before":["P = scratch.T.P","Q = scratch.T.Q"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["P = scratch.T.P","Q = scratch.T.Q"]}"#,
    ),
    (
        "mutual\n  data A {ℓ} : Type ℓ where\n    a : A\n  data B {ℓ κ} : Type ℓ where\n    b : B\n",
        "B",
        "B",
        "the data declarations of one `mutual` block form one kernel signature with ONE list of level parameters: `B` declares `{ℓ κ}` where `A` declares `{ℓ}`",
        r#"{"code":"mutual-data-differ-in-level-parameters","declared":"B = scratch.T.B","first":"A = scratch.T.A","first_levels":["ℓ"],"levels":["ℓ","κ"]}"#,
    ),
    (
        "mutual\n  f {ℓ} : ℕ → ℕ\n  f zero = zero\n  f (suc n) = g n\n\n  g : ℕ → ℕ\n  g zero = zero\n  g (suc n) = f n\n",
        "g",
        "g",
        "the functions of one `mutual` block share ONE list of level parameters (one eliminator serves them all): `g` declares `{}` where `f` declares `{ℓ}`",
        r#"{"code":"mutual-functions-differ-in-level-parameters","declared":"g = scratch.T.g","first":"f = scratch.T.f","first_levels":["ℓ"],"levels":[]}"#,
    ),
    (
        "mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\nmutual\n  f : E → ℕ\n  f ez = zero\n  f (es o) = zero\n\n  g : O → Type 0\n  g (os e) = ℕ\n",
        "g",
        "g",
        "`g`'s result type lives in another universe than the block's earlier functions': one eliminator serves the whole block, with ONE motive universe — the result types of a `mutual` block's functions must all be in the same `Type κ`; declare `g` before the block: the block's functions do not all call each other",
        r#"{"code":"mutual-functions-in-different-universes","first":"f = scratch.T.f","function":"g = scratch.T.g","parted":{"first":["g = scratch.T.g"],"then":["f = scratch.T.f"]}}"#,
    ),
    (
        "abbrev bad : ℕ\nbad = true\n\nruleset OnBad = (bad)\n",
        "OnBad",
        "bad",
        "`bad` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked",
        r#"{"code":"not-admitted","item":"bad"}"#,
    ),
    (
        "ruleset Applied = (← by ℕ other, nset)\n",
        "Applied",
        "by ℕ other",
        "a `ruleset` lists the bare names of declared lemmas, of constructors, of definitions to open and of other sets, and this entry is none of those. An applied lemma, a hypothesis, or a name that `open` brings in is written in the form's own list, beside the set",
        r#"{"back":true,"code":"ruleset-entry-is-no-bare-name"}"#,
    ),
    (
        "ruleset Sort = (ℕ, nset)\n",
        "Sort",
        "ℕ",
        "a `ruleset` lists lemmas, constructors, definitions to open and other sets, and `ℕ` is none of these",
        r#"{"back":false,"code":"ruleset-entry-of-a-kind-that-no-ruleset-lists","entry":"ℕ"}"#,
    ),
    // (what no word prints: whose constructors they are)
    (
        "data Even : Type 0 where\n  base : Even\n\ndata Odd : Type 0 where\n  base : Odd\n\nruleset Shared = (base, nset)\n",
        "Shared",
        "base",
        "2 constructors in scope here share this name, and an entry of a `ruleset` names one item. Say which is meant: write it behind the name of its data type, as `ℕ.zero` is written",
        r#"{"back":false,"code":"ruleset-entry-shared-by-constructors","data_types":["Even","Odd"],"entry":"base"}"#,
    ),
    (
        "axiom l : 𝕀 → ℕ\n",
        "l",
        "𝕀 → ℕ",
        "the type of the axiom `l` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ` (a pretype is, or has inside it, a cubical subtype, a partial type, or a function from `𝕀` or `𝔽`)",
        r#"{"as_written":true,"axiom":"l = scratch.T.l","code":"type-of-an-axiom-is-a-pretype"}"#,
    ),
    // (the type is none as it is written: the block's parameter makes it one)
    (
        "mod _ (i : 𝕀) where\n  axiom m : ℕ\n",
        "m",
        "ℕ",
        "the parameters of the `mod _` blocks around an axiom lead its type, and with them the type of `m` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ` (a pretype is, or has inside it, a cubical subtype, a partial type, or a function from `𝕀` or `𝔽`)",
        r#"{"as_written":false,"axiom":"m = scratch.T.m","code":"type-of-an-axiom-is-a-pretype"}"#,
    ),
];

#[test]
fn each_finding_of_the_session_has_its_data() {
    let mut codes: Vec<String> = Vec::new();
    for (text, declaration, place, words, matter) in ROWS {
        let src = format!("{BASE}{text}");
        let checked = check(src.clone(), None);
        let report = (checked.decls.iter().rev())
            .find(|d| d.name == *declaration)
            .unwrap_or_else(|| panic!("no report of {declaration}: {text}"));
        let e =
            (report.errors.first()).unwrap_or_else(|| panic!("{declaration} has no error: {text}"));
        assert_eq!(
            &src[e.span.start as usize..e.span.end as usize],
            *place,
            "{text}"
        );
        assert_eq!(*e.words(), **words, "{text}");
        assert_eq!(short(e, &src).to_string(), *matter, "{text}");
        assert_eq!(e.message.since(), Since::Whole, "{text}");
        codes.push(e.message.matter().expect("a matter").code().to_string());
    }
    assert!(codes.is_sorted(), "{codes:?}");
}

/// A module that a host asks for by name, and that cannot be loaded. (What else stops a module has its data held where a test draws it: `tests/carried.rs`, `below.rs`, `modules.rs`,
/// `tactics.rs`, `plugin.rs`, `native_key.rs`; or its words pinned in `matter/tests.rs`.)
#[test]
fn a_root_that_cannot_be_loaded_has_its_data() {
    let stopped = antt_terms::with_large_stack(|stack| {
        let texts = [("L".to_string(), String::new())].into_iter().collect();
        let mut modules = crate::session::MemoryModules(texts);
        let opts = crate::session::CheckOptions::on(stack);
        let c = crate::session::check_modules(&["L.Z".to_string()], &mut modules, opts)
            .expect("the session opens");
        let m = c.module("L.Z").expect("every root is accounted for");
        m.stopped.clone().expect("it is stopped")
    });
    assert_eq!(
        *stopped.words(),
        *"module `L.Z` could not be loaded: not found (no module `L.Z` in this library)"
    );
    assert_eq!(
        matter_of(&stopped),
        r#"{"code":"module-could-not-be-loaded","module":{"spelled":"L.Z","whole":"L.Z"},"why":{"not_yet_data":"why-of-the-loader"}}"#
    );
}

/// Why a file is no module of a library: each of the six, drawn by a file on the disk. (Their words, whole: `matter/tests.rs`; from the command line: `crates/antt/tests/cli_no_module.rs`.)
#[test]
fn each_reason_why_a_file_is_no_module_has_its_data() {
    let room = std::env::temp_dir().join(format!("antt-matter-no-module-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&room);
    let put = |at: &str, text: &str| {
        let path = room.join(at);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
        std::fs::write(&path, text).expect("written");
        path
    };
    let project = put("p/antt-project.json", r#"{"name":"l"}"#);
    put("p/src/Lib.antt", "");
    put("ill/antt-project.json", "{");
    let text = |path: &std::path::Path| serde_json::json!(path.display().to_string());
    let l = r#"{"spelled":"l"}"#;
    /// where the file lies in the room, and its matter, given its path
    type Row<'a> = (&'a str, &'a dyn Fn(&std::path::Path) -> String);
    let rows: [Row<'_>; 6] = [
        ("p/elsewhere/A.antt", &|file| {
            format!(
                r#"{{"code":"file-in-no-library-of-its-project","file":{},"libraries":[{l}],"project_file":{}}}"#,
                text(file),
                text(&project)
            )
        }),
        ("p/src/A.antt", &|file| {
            format!(
                r#"{{"code":"no-mod-lines-lead-to-the-file","file":{},"library":{l},"module":{{"spelled":"l.A","whole":"l.A"}},"why":{{"not_yet_data":"why-of-the-loader"}}}}"#,
                text(file)
            )
        }),
        ("none/A.antt", &|file| {
            format!(r#"{{"code":"no-project-file","file":{}}}"#, text(file))
        }),
        ("p/src/a.b/C.antt", &|file| {
            format!(
                r#"{{"code":"path-is-no-module-name","file":{},"library":{l}}}"#,
                text(file)
            )
        }),
        ("ill/A.antt", &|file| {
            format!(
                r#"{{"code":"project-file-cannot-be-used","file":{},"why":{{"not_yet_data":"why-a-project-file-cannot-be-used"}}}}"#,
                text(file)
            )
        }),
        ("p/src/Prim.antt", &|file| {
            format!(
                r#"{{"code":"unusable-module-name","file":{},"library":{l},"module":{{"spelled":"Prim","whole":"l.Prim"}},"why":{{"not_yet_data":"why-a-module-name-is-not-usable"}}}}"#,
                text(file)
            )
        }),
    ];
    for (at, data) in rows {
        let file = put(at, "");
        let stopped = antt_terms::with_large_stack({
            let file = file.clone();
            move |stack| {
                let opts = crate::session::CheckOptions::on(stack);
                let checked = crate::session::check_path(&file, "", opts);
                checked.stopped.expect("it is no module")
            }
        });
        assert_eq!(
            stopped.kind,
            crate::elab::error::ElabErrorKind::NoModule,
            "{at}"
        );
        assert_eq!(matter_of(&stopped), data(&file), "{at}");
        // (a host that asks only which module the file is gets the same sentence)
        let asked = crate::session::resolver_for(&file, antt_terms::StackBudget::UNLIMITED);
        assert_eq!(asked.err().as_deref(), Some(&*stopped.words()), "{at}");
        // (one sentence whole, with the clause that is not data yet)
        if at == "p/src/Prim.antt" {
            let why = crate::project::check_module_name("Prim").expect_err("it is antt's own");
            assert_eq!(
                stopped.words(),
                format!(
                    "this file lies under library `l`'s `src/` as module `Prim`, which is not a usable module name — {why}; rename or move the file"
                )
            );
        }
    }
    let _ = std::fs::remove_dir_all(&room);
}

/// The seventh reason: what a host's own resolver says of a text ([`crate::ide::Surface::with_resolver`]; that the words reach an editor's session: `tests/ide.rs`).
#[test]
fn what_the_resolver_of_a_host_says_has_its_data() {
    let path = std::path::Path::new("generated/Z.antt");
    let no = crate::session::NoModule::by_a_host(path, "this is no crate's".to_string());
    let stopped = no.refusal();
    assert_eq!(stopped.kind, crate::elab::error::ElabErrorKind::NoModule);
    assert_eq!(stopped.words(), "this is no crate's");
    assert_eq!(
        matter_of(&stopped),
        r#"{"code":"host-says-that-the-file-is-no-module","file":"generated/Z.antt","why":{"not_yet_data":"why-a-host-says-that-a-text-is-no-module"}}"#
    );
}

/// The words have steps of their own: a refusal that is found under a step limit has the place and the matter that it has under none.
#[test]
fn no_step_limit_takes_a_refusals_data() {
    // (two types that take steps to read back: forty constructors in each)
    let deep = |n: usize| format!("{}z{}", "s (".repeat(n), ")".repeat(n));
    let text = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
         data Fam : N → Type 0 where\n  fam : (n : N) → Fam n\n\n\
         have : Fam ({1})\nhave = fam ({1})\n\ntypes : Fam ({0})\ntypes = have\n\n\
         cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
         ccap : (i : 𝕀) → N\nccap i = com 0 1 (_. N) (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
         tubes : (p : (j : 𝕀) → N [ j = 0 ↦ z ]) (i k : 𝕀) → N\ntubes p i k = hcom 0 1 z [ i = 0 ↦ j. z | k = 0 ↦ j. p j ]\n\n\
         faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → N\nfaces i k = [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         Ext : Type 0\nExt = (i k : 𝕀) → N [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         Sub : (i k : 𝕀) → Type 0\nSub i k = N [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         path : (i : 𝕀) → N [ i = 0 ↦ s z | i = 1 ↦ s z ]\npath i = dbl (s (s z))\n\n\
         sub : (i : 𝕀) → (N [ i = 0 ↦ s z ])\nsub i = dbl (s (s z))\n",
        deep(41),
        deep(40)
    );
    antt_terms::with_large_stack(move |stack| {
        let under = |steps| {
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
            let opts = crate::session::CheckOptions::under(limits);
            let c = crate::session::check_file_with(&text, opts);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let first = c.decls.iter().filter_map(|d| d.errors.first());
            let its_own = |e: &&crate::elab::error::ElabError| e.kind.name().ends_with("Mismatch");
            let code = |e: &crate::elab::error::ElabError| e.message.matter().map(|it| it.code());
            let data = first
                .filter(its_own)
                .map(|e| (e.span, code(e), e.expected(), e.actual()));
            data.collect::<Vec<_>>()
        };
        let whole = under(antt_terms::store::Limits::DEFAULT_MAX_STEPS);
        assert_eq!(whole.len(), 9, "{whole:?}");
        for steps in (1..1200).step_by(37) {
            let found = under(steps);
            assert!(
                found.iter().all(|it| whole.contains(it)),
                "{steps}: {found:?}"
            );
        }
        assert_eq!(under(1200), whole);
    });
}

/// A limit that is met while a record's projection functions are built: the finding with the limit's figures, its kind, and its sentence whole, by hand, with each kind of limit's figures as the
/// report writes them; and then by a text, under a small term arena. (A step limit falls on the record first.)
#[test]
fn a_limit_met_while_projection_functions_are_built_has_its_data() {
    use antt_terms::store::{Resource, ResourceLimitExceeded};
