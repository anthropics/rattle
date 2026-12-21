// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elaborating session end to end (spec §4 through the kernel's front door): surface source
//! in, per-declaration verdicts and kernel normal forms out. Every test runs on the kernel's
//! large stack, as the `antt` command does.

use super::growth::grows_less_than;
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

/// Check `src` on the kernel's stack and hand the result to `f` there (the checked session
/// holds the kernel's term arena and is not `Send`; what `f` extracts is).
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn nf(src: &str, name: &str) -> String {
    let (src, name) = (src.to_string(), name.to_string());
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        c.normal_form(&name).unwrap_or_else(|e| {
            panic!(
                "{name} not admitted ({e}): {:?}",
                c.decls.iter().find(|d| d.name == name)
            )
        })
    })
}

type Verdicts = Vec<(String, Status, Option<EK>)>;

/// The status and first error kind of each declaration, by name.
fn verdicts(c: &Checked) -> Verdicts {
    c.decls
        .iter()
        .map(|d| {
            (
                d.name.clone(),
                d.status,
                d.errors.first().map(|e| e.kind.clone()),
            )
        })
        .collect()
}

fn kind_of_in(v: &Verdicts, n: &str) -> Option<EK> {
    v.iter()
        .find(|(m, ..)| m == n)
        .unwrap_or_else(|| panic!("no report for {n}: {v:?}"))
        .2
        .clone()
}

/// (accepted, verdicts)
fn check(src: &str) -> (bool, Verdicts) {
    with(src, |c| (c.accepted(), verdicts(c)))
}

/// The notes on the declaration `n` of `src`, each as the text that it points at and its words.
fn notes_on(src: &str, decls: &[crate::session::DeclReport], n: &str) -> Vec<(String, String)> {
    let d = (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    (d.notes.iter())
        .map(|(at, said)| {
            let text = &src[at.start as usize..at.end as usize];
            (text.to_string(), said.clone())
        })
        .collect()
}

/// The note on plain text under a face or hypothesis that can never hold, which `reads` tells of:
/// "it reads `0 = 1`", or "with `i = 0` assumed it reads `0 = 1`".
fn dead_text_note(reads: &str) -> String {
    format!(
        "this stands under a face or hypothesis that can never hold here ({reads}), so it is not checked or used: the empty system `[ ]` stands for it. To be rid of this note, write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component"
    )
}

/// Core text with the names of the checked text's own items as the text writes them: `pt` for
/// `"scratch.T.pt"`.
fn with_bare_names(core: String) -> String {
    core.replace(&format!("\"{}", super::own("")), "")
        .replace('"', "")
}

/// The admitted definition `name` as the kernel holds it, in the core text format: a line
/// `name : type` and a line `name = body`. Stored text prints as it was handed over.
fn held(c: &Checked, name: &str) -> String {
    let d = c.lookup_written(name).expect("an admitted definition");
    with_bare_names(
        antt_text::session::print_def(&c.globals, d, antt_terms::StackBudget::UNLIMITED)
            .expect("shallow enough to print")
            .expect("a definition"),
    )
}

/// The admitted data declaration of the sort `name` as the kernel holds it, in the core text format.
fn held_data(c: &Checked, name: &str) -> String {
    let Some(antt_terms::globals::DataName::Sort(s)) = c.globals.lookup_data(&c.kernel_name(name))
    else {
        panic!("no sort {name}")
    };
    with_bare_names(
        antt_text::session::print_data(&c.globals, s.data, antt_terms::StackBudget::UNLIMITED)
            .expect("shallow enough to print")
            .expect("a data declaration"),
    )
}

const NAT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool
";

#[test]
fn a_statement_too_far_right_behind_an_inner_block_is_told() {
    let text = "abbrev ◌>>=◌ : Type 0 → (Type 0 → Type 0) → Type 0\n◌>>=◌ a f = f a\n\nt : (Type 0 → Type 0) → Type 0\nt f = do\n  x ← f do\n      Unit {0}\n   f x\n";
    let said = |text: &str| {
        let c = crate::session::check_file(text, antt_terms::StackBudget::UNLIMITED);
        let refused = (c.stopped.iter()).chain(c.decls.iter().flat_map(|d| &d.errors));
        refused.map(|e| e.words().into_owned()).collect::<String>()
    };
    assert!(said(text).contains("start it at its block's column"));
    let with_a_last = said(&format!("{text}  x\n"));
    assert!(with_a_last.contains("for a new statement"), "{with_a_last}");
}

#[test]
fn a_part_at_the_statements_column_is_told_to_move_right() {
    let text = "infix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : Type 0 → Type 0 → Type 0 → Type 0\nif a then b else c = a\n\n\
                abbrev ◌>>◌ : Type 0 → Type 0 → Type 0\n◌>>◌ a b = a\n\nt : Type 0 → Type 0\nt A = do\n  if A then do\n    A\n  else A\n";
    let c = crate::session::check_file(text, antt_terms::StackBudget::UNLIMITED);
    let said = c.decls.last().expect("t").errors[0].words();
    assert!(said.ends_with("indent that line further"), "{said}");
    let text = text.replace("  else", "   else");
    let c = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls.last());
    // (a refusal behind a second block costs the next declaration nothing)
    let text = text.replace(
        "else A\n",
        "else do\n     A\n   A\n\nu : Type 1\nu = Type 0\n",
    );
    let c = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
    let refused = c.decls.iter().filter(|d| !d.errors.is_empty());
    assert_eq!(Vec::from_iter(refused.map(|d| &*d.name)), ["t"]);
}

/// §2.3 "`do`": an error in what the sugar makes is reported at the text of the statement that it was
/// made for, and an error in a term that is written, at that term.
#[test]
fn an_error_in_a_do_block_stands_at_its_statement() {
    let pre = format!(
        "{NAT}\ndata Box : Type 0 where\n  box : ℕ → Box\n\nabbrev ◌>>=◌ : Box → (ℕ → Box) → Box\n◌>>=◌ = elim [ box n ↦ λ f. f n ]\n\nabbrev ◌>>◌ : Box → Box → Box\n◌>>◌ a b = b\n"
    );
    for (ty, block, at) in [
        // the application that a statement stands for has the wrong type
        ("ℕ", "do\n  box zero\n  x ← box zero\n  box x", "box zero"),
        (
            "Box",
            "do\n  box zero\n  y ← do\n    x ← box zero\n    box x\n  box y",
            "",
        ),
        (
            "Bool → Box",
            "λ b. do\n  box zero\n  box do\n    x ← box zero\n    box x",
            "x ← box zero",
        ),
        // written terms: a right side, an annotation's clash, the last statement
        ("Box", "do\n  x ← zero\n  box x", "zero"),
        (
            "Box",
            "do\n  box zero\n  (x : Bool) ← box zero\n  box zero",
            "Bool",
        ),
        ("Box", "do\n  x ← box zero\n  suc x", "suc"),
        ("Box", "do\n  true\n  box zero", "true"),
        // on one line: the statement's text, and not the `;` beside it
        ("ℕ", "do box zero ; x ← box zero ; box x", "box zero"),
        (
            "Bool → Box",
            "λ b. do box zero ; box do x ← box zero ; box x",
            "x ← box zero",
        ),
        ("Box", "do x ← box zero ; suc x", "suc"),
    ] {
        let src = format!("{pre}\nabbrev t : {ty}\nt = {block}\n");
        let found = with(&src, |c| {
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            d.errors.first().map(|e| e.span)
        });
        let shown = found.map(|s| &src[s.start as usize..s.end as usize]);
        match at {
            "" => assert_eq!(shown, None, "{block}"),
            _ => assert_eq!(shown, Some(at), "{block}"),
        }
        // (each is the first such text of the block)
        if let Some(s) = found {
            let from = src.find("t = ").unwrap();
            assert_eq!(
                s.start as usize,
                from + src[from..].find(at).unwrap(),
                "{block}"
            );
        }
    }
}

/// The surface parser under a stack budget: text nested deeper than the thread can read — here
/// twenty thousand parentheses on a 4 MiB thread — stops the file with a located `ResourceLimit`
/// error (the parser's own, `ElabErrorKind::ResourceLimit`, named like the kernel's) instead of
/// overflowing the thread; the same file a hundred deep is admitted there (at two thousand
/// the parser is fine and it is the elaborator's and kernel's probed recursion that refuses
/// `deep`, as the next test shows for a value). The first syntax error stops a surface file, so
/// unlike a too-deep VALUE nothing after the refusal is elaborated.
#[test]
fn text_nested_deeper_than_the_stack_stops_the_file_with_resource_limit() {
    const STACK: usize = 4 << 20;
    fn src(depth: usize) -> String {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev before : ℕ\nbefore = zero\nabbrev deep : ℕ\ndeep = {}zero{}\n",
            "suc (".repeat(depth),
            ")".repeat(depth)
        )
    }
    let run = |depth: usize| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let c = crate::session::check_file_with(
                    &src(depth),
                    crate::session::CheckOptions::on(stack),
                );
                (c.stopped.clone(), verdicts(&c))
            })
            .unwrap()
            .join()
            .expect("no stack overflow, no stray panic")
    };
    let (stopped, _) = run(20_000);
    let e = stopped.expect("the deep file stops");
    assert_eq!(e.kind, EK::ResourceLimit, "{e:?}");
    assert!(
        e.message.finding().contains("deep nesting")
            && e.message.finding().contains("4 MiB of stack"),
        "{e:?}"
    );
    // located inside `deep`'s parentheses: past the header (65 bytes), before the end
    assert!(
        e.span.start > 65 && (e.span.start as usize) < src(20_000).len(),
        "{e:?}"
    );
    let (stopped, vs) = run(100);
    assert!(stopped.is_none(), "{stopped:?}");
    assert!(
        vs.iter().all(|v| v.1 == Status::Admitted),
        "every declaration of the shallow file is admitted: {vs:?}"
    );
}

/// A constructor PATTERN nested deeper than the thread can read: the scope checker's pattern
/// reader is its own recursion (a parenthesized pattern does not pass through the expression
/// reader), probed like it — twenty thousand nested `suc` patterns on a 4 MiB thread end in a
/// `ResourceLimit` error (the parser's, the scope checker's or the kernel's, whichever gives out
/// first on this build), never in a stack overflow; three deep is read and scoped as usual
/// (what the clause compiler then makes of the overlapping clauses is not this test's subject).
#[test]
fn a_pattern_nested_deeper_than_the_stack_is_refused_not_overflowed() {
    const STACK: usize = 4 << 20;
    fn src(depth: usize) -> String {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev f : ℕ → ℕ\nf {}x{} = x\nf y = y\n",
            "(suc ".repeat(depth),
            ")".repeat(depth)
        )
    }
    let run = |depth: usize| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let c = crate::session::check_file_with(
                    &src(depth),
                    crate::session::CheckOptions::on(stack),
                );
                (c.stopped.clone(), verdicts(&c))
            })
            .unwrap()
            .join()
            .expect("no stack overflow, no stray panic")
    };
    let (stopped, vs) = run(20_000);
    let refused = match stopped {
        Some(e) => e.kind == EK::ResourceLimit,
        None => vs.iter().any(|v| {
            v.0 == "f"
                && matches!(
                    v.2,
                    Some(EK::ResourceLimit)
                        | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
                )
        }),
    };
    assert!(
        refused,
        "the deep pattern is refused with ResourceLimit: {vs:?}"
    );
    let (stopped, vs) = run(3);
    assert!(stopped.is_none(), "{stopped:?}");
    assert!(
        vs.iter().all(|v| !matches!(
            v.2,
            Some(EK::ResourceLimit)
                | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
        )),
        "nothing in the shallow file is refused for depth: {vs:?}"
    );
}

/// FLAT text that nests deep. Each of these shapes is written without brackets piling up, so the
/// parser reads it in a loop or in a recursion of small frames and hands the later passes a
/// structure tens of thousands of levels deep: a right-associative operator chain and a run of
/// prefix operators (mixfix resolution recurses once per operator), nested one-line `mod _`
/// blocks (the scope checker's block reader recurses once per block; nested `where` blocks,
/// probed the same way, need a line and a deeper indentation per level, so no file of sane size
/// nests them deep), a flat `∨` chain in a cofibration (its formula reader), a flat constructor
/// pattern and a flat constructor field type with sixty thousand arguments (the scope checker's
/// spine readers and the elaborator's syntactic walk, now loops) and a level summed from thirty
/// thousand `+ 0`s (read by the grammar's one left-recursive loop; the scope checker sums the
/// chain instead of descending it). On a 4 MiB thread every one of them ends in a verdict —
/// refused with `ResourceLimit` by whichever probed pass gives out first, or, for the two whose
/// readers no longer recurse at all, the ordinary verdict — and never in a stack overflow, which
/// is what each did before its reader probed the budget or became a loop; three levels deep,
/// every shape is an ordinary admitted program (the pattern one an ordinary type error).
#[test]
fn flat_text_that_nests_deep_is_refused_or_read_never_overflowed() {
    const STACK: usize = 4 << 20;
    const HDR: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\n";
    fn src(shape: &str, n: usize) -> String {
        let body = match shape {
            "cons" => format!(
                "infixr 5 ◌∷◌\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\nabbrev t : List N\nt = {}[]\n",
                "z ∷ ".repeat(n)
            ),
            "prefix" => format!(
                "infixr 9 ¬◌\nabbrev ¬◌ : N → N\n¬ x = x\n\nabbrev t : N\nt = {}z\n",
                "¬ ".repeat(n)
            ),
            "mods" => format!(
                "{}data U : Type 0 where\n\nabbrev t : N\nt = z\n",
                "mod _ where ".repeat(n)
            ),
            // the same under a REFUSED header: the skipped body is walked (and probed) per level
            "skipmods" => format!(
                "mod _ (x : Undefined) where {}data U : Type 0 where\n\nt : N\nt = z\n",
                "mod _ where ".repeat(n)
            ),
            "cof" => format!(
                "abbrev t : (A : Type 0) (i : 𝕀) (u : [ i = 0 ] → A) → [ {} ] → A\nt A i u = u\n",
                vec!["i = 0"; n].join(" ∨ ")
            ),
            "apppat" => format!(
                "abbrev t : N → N\nt (s {}) = z\nt y = y\n",
                (0..n)
                    .map(|i| format!("x{i}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            "lvlplus" => format!("abbrev t : Type 1\nt = Type (0{})\n", " + 0".repeat(n)),
            "ctorapp" => format!(
                "data D : Type 0 where\n  c : s{} → D\n\nabbrev t : N\nt = z\n",
                " z".repeat(n)
            ),
            _ => unreachable!(),
        };
        format!("{HDR}{body}")
    }
    let run = |shape: &'static str, n: usize| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let c = crate::session::check_file_with(
                    &src(shape, n),
                    crate::session::CheckOptions::on(stack),
                );
                (c.stopped.clone(), verdicts(&c))
            })
            .unwrap()
            .join()
            .unwrap_or_else(|_| panic!("{shape} ×{n}: the thread died (a stack overflow aborts the whole test process before this)"))
    };
    let limit = |k: &Option<EK>| {
        matches!(
            k,
            Some(EK::ResourceLimit)
                | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
        )
    };
    // the recursions that probe: deep, each is refused for depth — by the file stopping or by
    // `t`'s own verdict — and located
    for (shape, n) in [
        ("cons", 40_000),
        ("prefix", 40_000),
        ("mods", 40_000),
        ("skipmods", 40_000),
        ("cof", 40_000),
    ] {
        let (stopped, vs) = run(shape, n);
        let refused = match &stopped {
            Some(e) => {
                e.kind == EK::ResourceLimit && e.message.finding().contains("4 MiB of stack")
            }
            None => vs.iter().any(|v| v.0 == "t" && limit(&v.2)),
        };
        assert!(
            refused,
            "{shape} ×{n} is refused with ResourceLimit: {stopped:?} {vs:?}"
        );
    }
    // the readers that became loops: deep is just long — the flat pattern and the flat
    // constructor field are the type errors they are at any length (`s` takes one argument),
    // the summed level an admitted `Type 0`
    for (shape, who) in [("apppat", "t"), ("ctorapp", "D")] {
        let (stopped, vs) = run(shape, 60_000);
        assert!(stopped.is_none(), "{shape}: {stopped:?}");
        assert!(
            vs.iter()
                .any(|v| v.0 == who && v.1 != Status::Admitted && !limit(&v.2)),
            "{shape} ×60000 is an ordinary rejection: {vs:?}"
        );
    }
    let (stopped, vs) = run("lvlplus", 30_000);
    assert!(stopped.is_none(), "lvlplus: {stopped:?}");
    assert!(
        vs.iter().all(|v| v.1 == Status::Admitted),
        "lvlplus ×30000 is admitted: {vs:?}"
    );
    // shallow, every shape is the ordinary program it looks like: read and scoped whole, nothing
    // refused for depth, `t` admitted (the pattern one is the same type error; what stands
    // inside the nested modules is the elaborator's business, not this test's)
    for shape in [
        "cons", "prefix", "mods", "cof", "lvlplus", "apppat", "ctorapp",
    ] {
        let (stopped, vs) = run(shape, 3);
        assert!(stopped.is_none(), "{shape} ×3: {stopped:?}");
        assert!(vs.iter().all(|v| !limit(&v.2)), "{shape} ×3: {vs:?}");
        let t = vs.iter().find(|v| v.0 == "t").map(|v| v.1);
        let want = if shape == "apppat" {
            Status::Rejected
        } else {
            Status::Admitted
        };
        assert_eq!(t, Some(want), "{shape} ×3: {vs:?}");
    }
}

/// A written `+` chain in a level is summed by the scope checker into one node (the chain is
/// read by a loop and may be longer than the stack): the sum is the level the summands give one
/// at a time — with a level parameter and a `⊔` underneath, and with nonzero summands.
#[test]
fn a_level_sum_is_the_level_of_its_summands() {
    let (ok, vs) = check(
        "abbrev idT {ℓ m} : Type ((ℓ ⊔ m) + 1 + 2 + 0 + 1) → Type ((ℓ ⊔ m) + 4)\nidT A = A\n\nabbrev c : Type (0 + 2 + 3)\nc = Type (1 + 3)\n\nabbrev bad : Type (0 + 2 + 3)\nbad = Type (2 + 3)\n",
    );
    assert!(!ok, "{vs:?}");
    let st = |n: &str| vs.iter().find(|v| v.0 == n).map(|v| v.1);
    assert_eq!(st("idT"), Some(Status::Admitted), "{vs:?}");
    assert_eq!(st("c"), Some(Status::Admitted), "{vs:?}");
    assert_eq!(st("bad"), Some(Status::Rejected), "{vs:?}");
}

/// `pub` on a clause line, rather than on the signature, is an error at the keyword,
/// recorded on no declaration; the clause still counts, so its function is complete and admitted.
#[test]
fn pub_on_a_clause_is_an_error_and_the_clause_still_counts() {
    let (status, loose) = with(
        &format!("{NAT}\nabbrev idn : ℕ → ℕ\nidn zero = zero\npub idn (suc n) = suc n\n"),
        |c| {
            let f = c.decls.iter().find(|d| d.name == "idn").expect("idn");
            let loose: Vec<String> = c
                .decls
                .iter()
                .filter(|d| d.name.is_empty())
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .collect();
            (f.status, loose)
        },
    );
    assert_eq!(status, Status::Admitted);
    assert_eq!(loose.len(), 1, "{loose:?}");
    assert!(
        loose[0].starts_with("`pub` goes on a signature"),
        "{loose:?}"
    );
}

/// Where the scope checker refuses a mark or an `unfolding` line (spec §4.14): a mark on a clause, a line that does not stand
/// directly under a signature. Each is an error at the word, recorded on no declaration, and what stands there is still read
/// and admitted. In a `mutual` block a member's mark or line is the block's error.
#[test]
fn a_mark_goes_on_a_signature_and_the_line_directly_under_one() {
    let f = "f : ℕ\nf = zero\n";
    for (text, says, admitted) in [
        (
            "g : ℕ → ℕ\nabbrev g zero = zero\ng (suc n) = n\n",
            "`abbrev` goes on a signature",
            "g",
        ),
        (
            "g : ℕ → ℕ\nunfoldable g zero = zero\ng (suc n) = n\n",
            "`unfoldable` goes on a signature",
            "g",
        ),
        (
            "unfolding f\ng : ℕ\ng = zero\n",
            "an `unfolding` line stands directly under the signature",
            "g",
        ),
        (
            "g : ℕ → ℕ\ng zero = zero\nunfolding f\ng (suc n) = n\n",
            "an `unfolding` line stands directly under the signature",
            "f",
        ),
        (
            "h : ℕ\nh = f\n\ng : Path ℕ h zero\nunfolding f\nunfolding h\ng = λ _. zero\n",
            "a definition has one `unfolding` line",
            "g",
        ),
    ] {
        let (loose, statuses) = with(&format!("{NAT}\n{f}\n{text}"), |c| {
            let loose: Vec<String> = (c.decls.iter().filter(|d| d.name.is_empty()))
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .collect();
            let statuses: Vec<(String, Status)> =
                c.decls.iter().map(|d| (d.name.clone(), d.status)).collect();
            (loose, statuses)
        });
        assert!(
            loose.iter().any(|m| m.starts_with(says)),
            "{text}: {loose:?}"
        );
        assert!(
            statuses.contains(&(admitted.to_string(), Status::Admitted)),
            "{text}: {statuses:?}"
        );
    }
    let all_said = |text: String| {
        with(&text, |c| {
            let said = (c.decls.iter()).flat_map(|d| d.errors.iter().map(|e| e.message.finding()));
            said.collect::<Vec<String>>()
        })
    };
    // (a name on the line that is a variable, and no definition, is refused)
    let said = all_said(format!(
        "{NAT}\nmod _ (n : ℕ) where\n  g : ℕ\n  unfolding n\n  g = n\n"
    ));
    assert!(
        said.iter()
            .any(|m| m.starts_with("`n` is a local variable here")),
        "{said:?}"
    );
    // (inside a `mutual` block a member's error is the block's)
    let refused = all_said(format!("{NAT}\nmutual\n  abbrev g : ℕ\n  g = zero\n"));
    assert!(
        refused
            .iter()
            .any(|m| m
                .contains("a `mutual` block unfolds as a whole, so `abbrev` stands on the block")),
        "{refused:?}"
    );
}

/// A chain of level solutions whose offsets add up past 2³² is refused in words.
#[test]
fn a_chain_of_level_solutions_past_the_bound_is_refused() {
    let all: String = (1..=300).map(|k| format!("let a{k} = U in ")).collect();
    let above = |k: u32| format!("let e{k} : ℕ = off a{} a{k} in ", k + 1);
    let chain: String = (1..300).rev().map(above).collect();
    for rest in ["same a1 ℕ", "let v : a300 = u in let r = same a1 ℕ in ?"] {
        let src = format!(
            "{NAT}\ndata U {{κ}} : Type κ where\n  u : U\n\nsame {{κ}} : Type κ → Type κ → ℕ\nsame A B = zero\n\n\
             off {{κ}} : Type (κ + 16777000) → Type κ → ℕ\noff A B = zero\n\ng : ℕ\ng = {all}{chain}{rest}\n"
        );
        let blames_antt = with(&src, |c| {
            let g = c.decls.iter().find(|d| d.name == "g").expect("reported");
            g.status == Status::Admitted || g.errors.iter().any(|e| e.blames_antt())
        });
        assert!(!blames_antt, "{rest}");
    }
}

/// The kernel's bound on written levels (2²⁴, `Level::INPUT_MAX`) is the elaborator's too,
/// wherever the level is written — a declared type, an offset on a parameter, a `⊔`, or a
/// universe inside a BODY, where the kernel never saw it: the body's type `Type (2³² …)` was
/// compared with the declared one first and the refusal read `TypeMismatch`. Exactly at the bound
/// is a level like any other.
#[test]
fn a_written_level_beyond_the_bound_is_refused_where_it_stands() {
    for (src, decl) in [
        ("abbrev t : Type 0\nt = Type 4294967295\n", "t"),
        ("abbrev u {ℓ} : Type 0\nu = Type (ℓ + 4294967295)\n", "u"),
        ("abbrev v : Type 4294967295 → Type 0\nv A = ℕ\n", "v"),
        ("abbrev w : Type 0\nw = Type (3 ⊔ 16777217)\n", "w"),
    ] {
        let (msg, kind) = with(&format!("{NAT}\n{src}"), move |c| {
            let d = c.decls.iter().find(|d| d.name == decl).expect("reported");
            let e = d.errors.first().expect("an error");
            (e.message.finding(), e.kind.clone())
        });
        assert_eq!(kind, EK::LevelTooLarge, "{decl}: {msg}");
        assert!(msg.contains("16777216"), "{decl}: {msg}");
    }
    let (ok, vs) = check("abbrev atMax : Type 16777216\natMax = Type 16777215\n");
    assert!(ok, "{vs:?}");
}

/// A level that is inferred past the bound, in text that the finished term does not hold: an argument that a `where`
/// function ignores, and an entry of a tactic's list. In the first two it lies in the value of `{n}`, where only the kernel sees it.
#[test]
fn an_inferred_level_beyond_the_bound_in_dropped_text_is_the_texts_fault() {
    let src = format!(
        "{NAT}\nabbrev big {{ℓ}} : (A : Type ℓ) → ℕ → ℕ\nbig A n = n\n\n\
         data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev fst : ℕ → ℕ → ℕ\nfst a b = a\n\n\
         forget {{ℓ}} : {{A : Type ℓ}} → A → ℕ\nforget a = zero\n\n\
         app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\nat : (a : ℕ) → P a → ℕ\nat a q = a\n\n\
         abbrev K : ℕ → Type 0\nK n = ℕ\n\nabbrev same : {{A : Type 0}} {{x : A}} → Path A x x\nsame {{x = x}} = λ _. x\n\n\
         along : {{A : Type 0}} {{x y : A}} → Path A x y → ℕ → ℕ\nalong q n = n\n\n\
         idl {{ℓ}} : ℕ → ℕ\nidl n = n\n\nabbrev up {{ℓ}} : ℕ\nup = suc (idl {{ℓ + 5}} zero)\n\n\
         below : {{n : ℕ}} → P (suc n) → ℕ\nbelow q = zero\n\n\
         given : Path ℕ zero (suc zero) → Path ℕ zero zero\ngiven e = same\n\n\
         ignored : (n : ℕ) (g : 𝕀 → K n) → ℕ\nignored zero g = zero\n\
         ignored (suc k) g = along (same {{x = g 0}}) (h (below (p (up {{16777212}}))))\n  where\n    h : ℕ → ℕ\n    h y = zero\n\n\
         listed : ℕ → ℕ\nlisted a = app (λ g. at a (search (p (fst a (below (p (up {{16777212}}))))))) a\n"
    );
    let (_, vs) = check(&src);
    let too_large = EK::KernelRejected(antt_terms::ErrorKind::LevelTooLarge);
    for decl in ["ignored", "listed"] {
        assert_eq!(kind_of_in(&vs, decl), Some(too_large.clone()), "{decl}");
    }
    let places = [
        "P zero → P zero\nt q = first_of (assumption, cc (p (X)))",
        "P zero → P zero\nt q = first_of (rw (same {x = X}), assumption)",
        "P zero → P zero\nt q = first_of (rw (given (cc (same {x = X}))), assumption)",
        "ℕ\nt = unfold forget in h (X)\n  where\n    h : ℕ → ℕ\n    h y = zero",
        "(n : ℕ) (g : 𝕀 → K n) → ℕ\nt zero g = zero\nt (suc k) g = along (same {x = k}) (h (X))\n  where\n    h : ℕ → ℕ\n    h y = g 0",
    ];
    let texts = [
        "big (Type N) zero",
        "big {_ + 16777000} (Type N) zero",
        "let T : Type (3 ⊔ _) = Type N in zero",
    ];
    for (place, text) in places.iter().flat_map(|p| texts.map(|t| (p, t))) {
        for (level, kind) in [(1 << 24, Some(EK::LevelTooLarge)), ((1 << 24) - 1, None)] {
            let text = place.replace('X', &text.replace('N', &level.to_string()));
            let (_, vs) = check(&format!("{src}\nt : {text}\n"));
            assert_eq!(kind_of_in(&vs, "t"), kind, "{text}");
        }
    }
}

/// The surface path under a stack budget (`CheckOptions::stack`, as the `antt` command passes
/// its thread's): a declaration whose check is a million Church successors deep, compared one by
/// one, on a 4 MiB thread. Conversion keeps its pending work on the heap
/// so this is no recursion at all: the declaration is
/// admitted — where the recursive checker it replaced had to answer `ResourceLimit` here — with
/// no stack overflow, and the declarations after it are elaborated and admitted too. The
/// budget's REJECTION path — and with it this crate's mapping of the kernel's `ResourceLimit` to
/// `KernelRejected` — keeps its witnesses elsewhere: antt-text's tower of stuck compositions,
/// the kernel's read-back and checker-depth tests; a surface-level witness here would need a
/// deep evaluation the parser can express flat, a follow-up for whoever finds one.
#[test]
fn a_declaration_a_million_conversions_deep_is_admitted_on_a_small_stack_and_the_file_goes_on() {
    const STACK: usize = 4 << 20;
    let src = "
abbrev Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N
abbrev mul : Nat → Nat → Nat
mul a b N s z = a N (b N s) z
abbrev two : Nat
two N s z = s (s z)
abbrev five : Nat
five N s z = s (s (s (s (s z))))
abbrev ten : Nat
ten = mul two five
abbrev tenb : Nat
tenb = mul five two
abbrev h : Nat
h = mul ten ten
abbrev hb : Nat
hb = mul tenb tenb
abbrev tk : Nat
tk = mul h h
abbrev tkb : Nat
tkb = mul hb hb
abbrev m : Nat
m = mul tk h
abbrev mb : Nat
mb = mul tkb hb
abbrev Eq3 : (A : Type 3) → A → A → Type 4
Eq3 A x y = (P : A → Type 3) → P x → P y
abbrev deep : Eq3 Nat m mb
deep P px = px
abbrev after : Nat
after = five
";
    let verdicts = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let c = crate::session::check_file_with(src, crate::session::CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            verdicts(&c)
        })
        .unwrap()
        .join()
        .expect("no stack overflow, no stray panic");
    let get = |n: &str| verdicts.iter().find(|v| v.0 == n).cloned().unwrap();
    assert_eq!(get("deep"), ("deep".into(), Status::Admitted, None));
    assert_eq!(get("after"), ("after".into(), Status::Admitted, None));
    assert_eq!(get("mb").1, Status::Admitted);
}

#[test]
fn definitions_data_and_application_go_through_the_kernel() {
    let src = format!(
        "{NAT}
abbrev one : ℕ
one = suc zero

abbrev id {{ℓ}} : (A : Type ℓ) → A → A
id A x = x

abbrev two : ℕ
two = id {{0}} ℕ (suc one)

abbrev compose {{ℓ}} : {{A B C : Type ℓ}} → (B → C) → (A → B) → A → C
compose g f = λ x. g (f x)

-- constructors η-expand against a function type
abbrev plus2 : ℕ → ℕ
plus2 = compose {{0}} {{A = ℕ}} {{B = ℕ}} {{C = ℕ}} suc suc

abbrev four : ℕ
four = plus2 two

-- an implicit answered by the body's own binder, and one inserted silently
abbrev const {{ℓ}} : {{A : Type ℓ}} {{B : Type ℓ}} → A → B → A
const = λ {{A}} a b. a

abbrev k : ℕ
k = const {{0}} {{A = ℕ}} {{B = Bool}} four true

-- let, typed and untyped
abbrev five : ℕ
five = let n : ℕ = suc four in let m = n in m
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(v.len(), 11);
    assert_eq!(nf(&src, "four"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "k"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "five"), "suc (suc (suc (suc (suc zero))))");
    // the elaborated signature is the kernel's Π with the binder names kept, printed with the signature's braces
    assert_eq!(
        with(&src, |c| c.ty("compose")).as_deref(),
        Some("{A : Type ℓ} → {B : Type ℓ} → {C : Type ℓ} → (B → C) → (A → B) → A → C")
    );
}

/// Implicit λ-insertion follows the signature's skeleton through the body's whole binder list, not
/// just its leading implicits (s4 §4.11 "Implicit λ-insertion"): after an explicit `λ A.` an
/// implicit position is inserted unnamed (`λ A v.` binds `v` to the vector, not to the length) or
/// bound by a `{n}` written there; a `{b}` naming a later implicit lets the earlier one be
/// inserted; a typed group may straddle an inserted implicit; a `[φ]` before one is entered
/// silently, also when no written binder is left (`faceCl i = idv`); a nested λ may name it
/// (`λ A. λ {n} v. n`); a `{m}` naming no implicit there lists the ones available; and a `{x}`
/// where the signature has no implicit says so.
#[test]
fn implicit_lambdas_are_inserted_after_explicit_binders() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev len0 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
len0 = λ A v. zero

abbrev len : (A : Type 0) {n : ℕ} → Vec A n → ℕ
len = λ A {n} v. n

abbrev two : ℕ
two = len ℕ (cons zero (cons zero nil))

abbrev snd : {a : ℕ} {b : ℕ} → Vec ℕ a → Vec ℕ b → ℕ
snd = λ {b} v w. b

abbrev one : ℕ
one = snd nil (cons zero nil)

abbrev both : (A : Type 0) {n : ℕ} (B : Type 0) → Vec A n → B → ℕ
both = λ (A B : Type 0) v b. zero

abbrev face : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → ℕ
face = λ i v. zero

abbrev idv : {n : ℕ} → Vec ℕ n → Vec ℕ n
idv v = v

abbrev faceCl : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → Vec ℕ n
faceCl i = idv

abbrev facePF : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → Vec ℕ n
facePF = λ i. idv

abbrev skipF : (i : 𝕀) {a : ℕ} → [ i = 0 ] → {b : ℕ} → Vec ℕ a → Vec ℕ b → ℕ
skipF = λ i {b} v w. b

abbrev nest : (A : Type 0) {n : ℕ} → Vec A n → ℕ
nest = λ A. λ {n} v. n

abbrev bad2 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
bad2 = λ A {m} v. m

abbrev tailElim : {n : ℕ} → Vec ℕ n → ℕ
tailElim = λ {n} v. elim v as (λ k w. ℕ) [ nil ↦ zero | cons x (xs → h) ↦ suc h ]

abbrev twoT : ℕ
twoT = tailElim (cons zero (cons zero nil))

abbrev len5 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
len5 A {n} v = n

abbrev len6 : (A : Type 0) {n : ℕ} → Vec A n → Vec A n
len6 A v = v

abbrev two5 : ℕ
two5 = len5 ℕ (cons zero (cons zero nil))

abbrev bad : (A : Type 0) → ℕ → ℕ
bad = λ A {n}. n
";
    let decls = with(src, |c| c.decls.clone());
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    for ok in [
        "len0", "len", "snd", "both", "face", "faceCl", "facePF", "nest", "len5", "len6",
        "tailElim",
    ] {
        assert_eq!(status(ok), Status::Admitted, "{ok}: {decls:?}");
    }
    assert_eq!(nf(src, "two"), "suc (suc zero)");
    assert_eq!(nf(src, "one"), "suc zero");
    // the clause form aligns its patterns with the skeleton the same way (matches §3.8 INTRO)
    assert_eq!(nf(src, "two5"), "suc (suc zero)");
    // an `elim [ … ]` right after `λ {n}.` is still in tail position of the signature
    assert_eq!(nf(src, "twoT"), "suc (suc zero)");
    let bad2 = decls.iter().find(|d| d.name == "bad2").unwrap();
    assert_eq!(bad2.status, Status::Rejected);
    assert!(
        bad2.errors[0]
            .message
            .finding()
            .contains("the implicit(s) here: `{n}`"),
        "{bad2:?}"
    );
    let bad = decls.iter().find(|d| d.name == "bad").unwrap();
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(bad.errors[0].kind, EK::CannotInfer);
    assert!(
        bad.errors[0]
            .message
            .finding()
            .contains("answers no implicit here"),
        "{bad:?}"
    );
}

/// An `elim` with no motive is a body behind `[φ] →`, also where the signature has an implicit position before the face or after it (spec §4.10).
#[test]
fn an_elim_is_a_body_behind_a_face_with_implicits_around() {
    let src = format!(
        "{NAT}
data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)

abbrev opens : (i : 𝕀) → [ i = 0 ] → {{m : ℕ}} → Fin m → ℕ
opens i = elim [ fz k ↦ zero | fs k (j → h) ↦ suc h ]

abbrev one : ℕ
one = opens 0 (fs (suc zero) (fz zero))

abbrev further_on : (i : 𝕀) → [ i = 0 ] → Bool → {{m : ℕ}} → Fin m → ℕ
further_on i = elim [ true ↦ λ {{m}} j. m | false ↦ λ j. zero ]

abbrev before : (i : 𝕀) {{n : ℕ}} → [ i = 0 ] → Bool → Fin n → Bool
before i = elim [ true ↦ λ j. false | false ↦ λ j. true ]

abbrev two_faces : (i j : 𝕀) → [ i = 0 ] → {{n : ℕ}} → [ j = 0 ∨ j = 1 ] → {{m : ℕ}} → Fin m → Fin n → ℕ
two_faces i j = elim [ fz k ↦ λ x. k | fs k y ↦ λ x. k ]

abbrev on_a_value : (φ : 𝔽) (b : Bool) → [ φ ] → {{m : ℕ}} → Fin m → ℕ
on_a_value φ b {{m}} = elim b [ true ↦ λ j. m | false ↦ λ j. zero ]

-- (m is bound before the face, so the match cannot solve it)
abbrev bound_before : (i : 𝕀) {{m : ℕ}} → [ i = 0 ] → Fin m → ℕ
bound_before i = elim [ fz k ↦ k | fs k j ↦ k ]
"
    );
    let (_, v) = check(&src);
    let refused: Vec<_> = v.iter().filter(|d| d.1 != Status::Admitted).collect();
    assert!(
        matches!(refused[..], [(name, _, Some(EK::IndexEquationNotSolved))] if name == "bound_before"),
        "{v:?}"
    );
    assert_eq!(nf(&src, "one"), "suc zero");
}

#[test]
fn an_implicit_named_twice_in_a_list_of_patterns_is_told_so() {
    let one = "abbrev f : {A : Type 0} → A → ℕ → A\n";
    let two = "abbrev f : {A : Type 0} → A → {A : Type 0} → A → ℕ → ℕ\n";
    let vec = "data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\nabbrev f : {k : ℕ} → Vec k → ℕ\nf nil = zero\n";
    let mismatch = EK::TypeMismatch;
    let last = "`{A = …}`: a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}`; remove";
    let next = "`{A = …}`: a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}` before its next explicit argument; remove";
    let field = "`{n = …}`: a pattern before this one already names `cons`'s implicit `{n}`, and `cons` has no further `{n}`; remove";
    let nowhere = "`{A}`: the signature has no implicit `A` at this position";
    for (sig, clauses, kind, at, says) in [
        (one, "f {A} a n {A = B} = a", &mismatch, "", last),
        (two, "f {A} a {A = B} {A = C} b n = n", &mismatch, "", next),
        (
            one,
            "f {A} a zero = a\nf {A} {A = B} a (suc n) = a",
            &mismatch,
            "",
            next,
        ),
        (
            one,
            "f {A} a zero {A = B} = a\nf {A} a (suc n) = a",
            &mismatch,
            "",
            last,
        ),
        (vec, "f (cons {n} {n = m} x xs) = m", &mismatch, "", field),
        // a second implicit of that name stands after the next explicit argument
        (two, "f {A} {A = B} a b n = n", &mismatch, "", next),
        (
            two,
            "f {A} {A = B} a b zero = zero\nf a b (suc n) = n",
            &mismatch,
            "",
            next,
        ),
        // no repeats: written too late, or behind an implicit of that name that is still unnamed
        (one, "f a {A = B} n = a", &mismatch, "", nowhere),
        (two, "f a {A = B} {A = C} b n = n", &mismatch, "", nowhere),
        (
            two,
            "f a {A = B} {A = C} b zero = zero\nf a b (suc n) = n",
            &mismatch,
            "",
            nowhere,
        ),
    ] {
        let src = format!("{NAT}\n{sig}{clauses}\n");
        let f = with(&src, |c| c.decls.iter().find(|d| d.name == "f").cloned()).unwrap();
        assert_eq!(f.status, Status::Rejected, "{clauses}");
        assert_eq!(&f.errors[0].kind, kind, "{clauses}: {f:?}");
        let message = &f.errors[0].message.finding();
        assert!(
            message.starts_with(&format!("{at}{says}")),
            "{clauses}: {message}"
        );
    }
    // two implicits of one name, each named once
    assert!(check(&format!("{NAT}\n{two}f {{A}} a {{A = B}} b n = n\n")).0);
}

#[test]
fn records_sigma_and_projections() {
    let src = format!(
        "{NAT}
record Pair {{ℓ}} (A B : Type ℓ) : Type ℓ where
  fst : A
  snd : B

abbrev p : Pair {{0}} ℕ Bool
p = record {{ snd = true ; fst = suc zero }}   -- any order; reordered to the declaration's

abbrev q : ℕ
q = p.fst

abbrev swapped : Bool × ℕ
swapped = (p.snd , p.fst)

abbrev first : Bool
first = swapped.0

-- a dependent Σ: the second component's type mentions the first
abbrev dep : (b : Bool) × Pair {{0}} Bool ℕ
dep = (false , record {{ fst = first ; snd = q }})

abbrev inner : ℕ
inner = dep.1.snd
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "q"), "suc zero");
    assert_eq!(nf(&src, "first"), "true");
    assert_eq!(nf(&src, "inner"), "suc zero");
}

/// A record FIELD's type may open with implicit binders (spec §4.11 lists a field's type among
/// the declared telescopes): decided determined at the declaration with the
/// parameters and earlier fields given; an earlier field met in a later field's type, a
/// projection `r.f`, the projection function `R.f r` and a record literal's `f = …` all treat them
/// as a definition's implicits — inserted and solved, result-determined ones where the use is
/// checked against a type, nameable `{X = e}`, bound by `λ {X}` or inserted in a literal. A field
/// implicit its type cannot determine refuses the record at that field.
#[test]
fn record_fields_may_bind_implicits() {
    let src = format!(
        "{NAT}
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

record Cat (Ob : Type 0) : Type 1 where
  Hom  : Ob → Ob → Type 0
  id   : {{X : Ob}} → Hom X X
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  twice : {{X : Ob}} (f : Hom X X) → Hom X X
  -- a field TYPE using the earlier fields with their implicits inserted (`comp id f`)
  law  : {{X Y : Ob}} (f : Hom X Y) (P : Hom X Y → Type 0) → P (comp id f) → P f

abbrev ℕCat : Cat ℕ
-- `zero + f` computes to `f`, so `law`'s value is the identity
ℕCat = record {{ Hom = λ _ _. ℕ ; id = zero ; comp = λ {{X}} {{Y}} {{Z}} f g. f + g ; twice = λ f. f + f ; law = λ f P p. p }}

abbrev viaProj : ℕ
viaProj = ℕCat.comp {{X = zero}} {{Y = zero}} {{Z = zero}} (ℕCat.twice {{X = zero}} (suc zero)) (suc zero)

abbrev viaFn : (𝒞 : Cat ℕ) (x : ℕ) → 𝒞.Hom x x
viaFn 𝒞 x = Cat.comp 𝒞 𝒞.id (Cat.id 𝒞 {{X = x}})

abbrev atℕ : ℕ
atℕ = viaFn ℕCat zero
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "viaProj"), "suc (suc (suc zero))");
    // judged on the SETTLED types, after the record's horizon: a `_` in f's type that only the
    // later field g solves (to `Vec ℕ`) leaves f's `{{x}}` in pattern position — admitted
    let later = format!(
        "{NAT}
data D (F : ℕ → Type 0) : Type 1 where
  mk : D F

abbrev at : {{F : ℕ → Type 0}} → D F → ℕ → Type 0
at {{F = F}} d n = F n

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

abbrev PathP : (A : 𝕀 → Type 0) → A 0 → A 1 → Type 0
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} a b = PathP (λ _. A) a b

record R : Type 1 where
  f : (d : D _) {{x : ℕ}} → at d x → ℕ
  g : (n : ℕ) (y : Vec ℕ n) → f mk {{x = n}} y ≡ zero
"
    );
    let (ok, v) = check(&later);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "atℕ"), "zero");
}

/// A constructor of a `mod _` block shares its name with those above the block, inside the block as below it, and an operator shares their fixity (spec §3.4).
#[test]
fn a_constructor_of_a_module_block_shares_its_name_with_those_above() {
    let src = format!(
        "{NAT}
data Same {{A : Type 0}} (x : A) : A → Type 0 where
  same : Same x x

infixr 5 ◌∷◌
data A : Type 0 where
  k : A
  ◌∷◌ : ℕ → A → A

mod _ (n : ℕ) where
  mod _ (m : ℕ) where
    data B : Type 0 where
      k : B
      ◌∷◌ : ℕ → B → B
      swap : (x : B) (i : 𝕀) → B [ i = 0 ↦ n ∷ m ∷ x | i = 1 ↦ m ∷ n ∷ x ]

    data At : A → Type 0 where
      k : At k

    abbrev outer : A
    outer = n ∷ m ∷ k

    abbrev inner : B
    inner = n ∷ m ∷ k

    abbrev first : A → ℕ
    first k = n
    first (x ∷ y) = x

    which_inside : Same k k
    which_inside = same

  data C : Type 0 where
    k : C

  abbrev all : A × B zero × At zero k × C
  all = (k , k , k , k)

abbrev below : ℕ
below = first zero zero (suc zero ∷ zero ∷ k)

which_below : Same k k
which_below = same
"
    );
    let (_, v) = check(&src);
    let refused: Vec<_> = (v.iter().filter(|d| d.1 != Status::Admitted))
        .map(|(name, _, kind)| (name.as_str(), kind.clone()))
        .collect();
    let no_type = Some(EK::CannotInfer);
    assert_eq!(
        refused,
        [("which_inside", no_type.clone()), ("which_below", no_type)],
        "{v:?}"
    );
    assert_eq!(nf(&src, "below"), "suc zero");
}

#[test]
fn parametrized_data_and_constructor_checking() {
    let src = format!(
        "{NAT}
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
  nil : List A
  cons : A → List A → List A

data Maybe {{ℓ}} (A : Type ℓ) : Type ℓ where
  nothing : Maybe A
  just : A → Maybe A

abbrev l2 : List {{0}} ℕ
l2 = cons zero (cons (suc zero) nil)

abbrev m : Maybe {{0}} (List {{0}} Bool)
m = just (cons true nil)

-- an infinitary recursive field
data Tree {{ℓ}} (A : Type ℓ) : Type ℓ where
  leaf : Tree A
  node : (ℕ → Tree A) → A → Tree A

abbrev t : Tree {{0}} Bool
t = node (λ n. leaf) false

abbrev size1 : Tree {{0}} Bool → ℕ
size1 = λ t. suc zero
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "l2"), "cons zero (cons (suc zero) nil)");
    assert_eq!(nf(&src, "t"), "node (λ n. leaf) false");
}

#[test]
fn a_mutual_block_of_data_declarations_is_one_signature() {
    // spec §4.12 as built: the block's sorts are one kernel signature — a recursive field may
    // target a sibling sort, the constructors are numbered through the block, every declaration
    // gets a report, and the kernel knows Even and Odd as sorts 0 and 1 of ONE declaration
    let src = format!(
        "{NAT}
mutual
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc  : {{n : ℕ}} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc  : {{n : ℕ}} → Even n → Odd (suc n)

abbrev three : Odd (suc (suc (suc zero)))
three = osuc (esuc (osuc ezero))
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    let names: Vec<&str> = v.iter().map(|(n, ..)| n.as_str()).collect();
    assert_eq!(names, ["ℕ", "Bool", "Even", "Odd", "three"]);
    assert_eq!(nf(&src, "three"), "osuc (esuc (osuc ezero))");
    let (sorts, cons) = with(&src, |c| {
        let d = c
            .globals
            .datas()
            .iter()
            .flatten()
            .last()
            .expect("a data declaration");
        (
            d.sorts
                .iter()
                .map(|s| s.name.to_string())
                .collect::<Vec<_>>(),
            d.cons
                .iter()
                .map(|k| (k.name.to_string(), k.sort))
                .collect::<Vec<_>>(),
        )
    });
    assert_eq!(sorts, [super::own("Even"), super::own("Odd")]);
    assert_eq!(
        cons,
        [
            (super::own("ezero"), 0),
            (super::own("esuc"), 0),
            (super::own("osuc"), 1)
        ]
    );
    // one parameter telescope for the block: a mismatch is refused, on the first declaration,
    // and every declaration of the block is rejected with it
    let bad = format!(
        "{NAT}
mutual
  data T : Type 0 where
    tn : ℕ → F ℕ → T
  data F (A : Type 0) : Type 0 where
    fe : F A
"
    );
    let (ok, v) = check(&bad);
    assert!(!ok);
    // (the error lies in F's text, so F's report carries it; T shares the verdict)
    let f = v.iter().find(|(n, ..)| n == "F").expect("F");
    assert_eq!(
        (f.1, f.2.clone()),
        (Status::Rejected, Some(EK::TypeMismatch))
    );
    let t = v.iter().find(|(n, ..)| n == "T").expect("T");
    assert_eq!((t.1, t.2.clone()), (Status::Rejected, None));
    // a level-polymorphic block: one {ℓ} list for the signature, on every entered name, so uses
    // with the level written or omitted both check
    let poly = format!(
        "{NAT}
mutual
  data LA {{ℓ}} (X : Type ℓ) : Type ℓ where
    la : X → LB X → LA X
    lz : LA X
  data LB {{ℓ}} (X : Type ℓ) : Type ℓ where
    lb : LA X → LB X

abbrev vla : LA {{0}} ℕ
vla = la zero (lb lz)

abbrev vlb : LB Bool
vlb = lb (la true (lb lz))
"
    );
    let (ok, v) = check(&poly);
    assert!(ok, "{v:?}");
    // a block inside an anonymous module: the module's telescope leads every declaration of it,
    // so the one signature takes `X` as its parameter and both sorts are at it (spec §4.12)
    let in_module = format!(
        "{NAT}
mod _ (X : Type 0) where
  mutual
    data MA : Type 0 where
      ma : X → MB → MA
    data MB : Type 0 where
      mb : MA → MB
      me : MB

abbrev vma : MA ℕ
vma = ma zero (mb (ma (suc zero) me))
"
    );
    let (ok, v) = check(&in_module);
    assert!(ok, "{v:?}");
    let (sorts, params) = with(&in_module, |c| {
        let d = c
            .globals
            .datas()
            .iter()
            .flatten()
            .last()
            .expect("a data declaration");
        let sorts: Vec<String> = d.sorts.iter().map(|s| s.name.to_string()).collect();
        (sorts, d.nparams())
    });
    assert_eq!(sorts, [super::own("MA"), super::own("MB")]);
    assert_eq!(params, 1);
    assert_eq!(nf(&in_module, "vma"), "ma zero (mb (ma (suc zero) me))");
    // a block with no declaration in it (fixity lines only) admits nothing and does not crash
    let empty = format!("{NAT}abbrev ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ m n = n\nmutual\n  infixl 6 ◌+◌\n");
    let (ok, v) = check(&empty);
    assert!(ok, "{v:?}");
}

/// A `mutual` block of DEFINITIONS inside `mod _ (Γ)` (spec §4.12 with matches §11.9 as built): Γ is
/// the block's common context — every signature and body is elaborated under it and closed over
/// it —, and a parameter of the matched types that is a term of that context (the block's `A`
/// in `Tree A`) is mentioned by the shared motives and methods as it is, the same term in every
/// member; one that is a member's own argument is abstracted. The kernel sees closed
/// definitions taking Γ first. A closed parameter at the top level (`Tree ℕ`) is the same case
/// with an empty common context; two members fixing a parameter differently, or one fixing it
/// and one taking it as an argument, are refused at the later member's root split.
#[test]
fn a_mutual_block_of_definitions_inside_an_anonymous_module() {
    const TREES: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil  : Forest A
    fcons : Tree A → Forest A → Forest A

abbrev grove : Forest ℕ
grove = fcons (node zero fnil) (fcons (node (suc zero) fnil) fnil)
";
    // the block's `A` is the parameter of both matched types and its `w` is used in a body;
    // `sizeF` is admitted as `Π (A : Type 0) (w : ℕ). Forest A → ℕ`
    let src = format!(
        "{TREES}
mod _ (A : Type 0) (w : ℕ) where
  abbrev mutual
    sizeT : Tree A → ℕ
    sizeT (node a f) = suc (sizeF f)
    sizeF : Forest A → ℕ
    sizeF fnil        = w
    sizeF (fcons t f) = sizeT t + sizeF f

  abbrev both : Forest A → ℕ
  both f = sizeF f + sizeF fnil

abbrev two : ℕ
two = sizeF ℕ zero grove + both ℕ (suc zero) fnil
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "two"), "suc (suc (suc (suc zero)))");
    let ty = with(&src, |c| c.ty("sizeF").expect("sizeF admitted"));
    // (`w`'s binder prints anonymously: the type after it does not mention it)
    assert_eq!(ty, "(A : Type 0) → ℕ → Forest A → ℕ");
    // each member's report carries its OWN admission's kernel steps (so the block's members sum
    // to the block's kernel work and the file total counts it); the block's one elaboration
    // task's steps stay on the first member
    let (t_k, f_k, t_e, f_e) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("member").steps;
        (
            get("sizeT").kernel,
            get("sizeF").kernel,
            get("sizeT").elaboration,
            get("sizeF").elaboration,
        )
    });
    assert!(
        t_k > 0 && f_k > 0 && t_e > 0 && f_e == 0,
        "{t_k} {f_k} {t_e} {f_e}"
    );
    // a closed parameter at the top level: the empty common context's case
    let closed = format!(
        "{TREES}
abbrev mutual
  cntT : Tree ℕ → ℕ
  cntT (node a f) = a + cntF f
  cntF : Forest ℕ → ℕ
  cntF fnil        = zero
  cntF (fcons t f) = cntT t + cntF f

abbrev three : ℕ
three = cntF (fcons (node (suc (suc zero)) fnil) grove)
"
    );
    let (ok, v) = check(&closed);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&closed, "three"), "suc (suc (suc zero))");
    // two instances of the signature in one block, and a parameter one member fixes while the
    // other abstracts it: the refusal is the block's, told once, at its first member, and the other shares the verdict
    for (bad, told_at, other) in [
        (
            "mod _ (A B : Type 0) where
  abbrev mutual
    sT : Tree A → ℕ
    sT (node a f) = suc (sF f)
    sF : Forest B → ℕ
    sF fnil        = zero
    sF (fcons t f) = sT t
",
            "sT",
            "sF",
        ),
        (
            "mod _ (A : Type 0) where
  abbrev mutual
    sT : {X : Type 0} → Tree X → ℕ
    sT (node a f) = suc (sF f)
    sF : Forest A → ℕ
    sF fnil        = zero
    sF (fcons t f) = sT t
",
            "sT",
            "sF",
        ),
        // (and a member rooted at another data signature than the first member's: told at the member that differs)
        (
            "abbrev mutual
  sT : Tree ℕ → ℕ
  sT (node a f) = a
  h : ℕ → ℕ
  h zero    = zero
  h (suc n) = h n
",
            "h",
            "sT",
        ),
    ] {
        let src = format!("{TREES}{bad}");
        let (ok, v) = check(&src);
        assert!(!ok, "{v:?}");
        let told = v.iter().find(|(n, ..)| n == told_at).expect(told_at);
        assert_eq!(
            (told.1, told.2.clone()),
            (Status::Rejected, Some(EK::NotYetSupported)),
            "{v:?}"
        );
        let other = v.iter().find(|(n, ..)| n == other).expect("the other");
        assert_eq!(
            (other.1, other.2.clone()),
            (Status::Rejected, None),
            "{v:?}"
        );
    }
}

/// A hole or an undetermined placeholder in the signatures of a `mutual` function block — the
/// enclosing `mod _`'s telescope included, which those signatures are what settles — withholds
/// the block (has-holes, or unsolved when there are only obligations), the goal or obligation
/// reported on the member it lies in (every signature must stand alone before a body is read),
/// rather than rejecting it.
#[test]
fn an_open_signature_withholds_a_mutual_block_with_its_obligation() {
    let src = format!(
        "{NAT}
data D (X : Type 0) : Type 0 where
  d : X → D X

mutual
  data E (n : ℕ) : Type 0 where
    ee : E n
    es : O n → E n
  data O (n : ℕ) : Type 0 where
    os : E n → O n

mod _ (x : D _) where
  abbrev mutual
    cE : E zero → ℕ
    cE ee     = zero
    cE (es o) = suc (cO o)
    cO : O zero → ℕ
    cO (os e) = suc (cE e)
"
    );
    let (ok, v) = check(&src);
    assert!(!ok, "{v:?}");
    // (the placeholder stands in the module telescope, before the first member: reported on it;
    // the sibling shares the verdict)
    for m in ["cE", "cO"] {
        let d = v.iter().find(|(n, ..)| n == m).expect("a member");
        assert_eq!((d.1, d.2.clone()), (Status::Unsolved, None), "{v:?}");
    }
    let (obligations, sig) = with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "cE").unwrap();
        (d.obligations.len(), d.signature)
    });
    assert_eq!(obligations, 1);
    assert_eq!(sig, crate::report::Signature::HasHoles);
}

/// A placeholder in the module telescope that an EARLIER member's signature mentions and a LATER
/// member's signature solves: every signature is zonked after the whole block's signatures, so
/// the earlier member's admitted type carries the solution, not the open metavariable.
#[test]
fn a_later_signature_settles_an_earlier_members_placeholder() {
    let src = format!(
        "{NAT}
data D (X : Type 0) : Type 0 where
  d : X → D X

mutual
  data E (n : ℕ) : Type 0 where
    ee : E n
    es : O n → E n
  data O (n : ℕ) : Type 0 where
    os : E n → O n

mod _ (x : D _) where
  abbrev mutual
    cE : Id (D _) x x → E zero → ℕ
    cE p ee     = zero
    cE p (es o) = suc (cO p o)
    cO : Id (D ℕ) x x → O zero → ℕ
    cO p (os e) = suc (cE refl e)

abbrev two : ℕ
two = cO (d zero) refl (os (es (os ee)))
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    let ty = with(&src, |c| c.ty("cE").expect("cE admitted"));
    assert_eq!(ty, "(x : D ℕ) → Id (D ℕ) x x → E zero → ℕ");
    assert_eq!(nf(&src, "two"), "suc (suc (suc zero))");
}

/// Spec §4.5, "A step waits". `assumption` waits for the next argument, as where `R` is written; and `o`'s check, which wakes the step, does not hide its refusal.
#[test]
fn a_step_is_read_like_any_spine_and_its_refusal_is_final() {
    let src = format!(
        "{NAT}
record R : Type 1 where
  ap : {{X : Type 0}} → (X → ℕ) → X → ℕ

record P : Type 0 where
  a : ℕ

data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

abbrev after {{ℓ}} : {{C : Type ℓ}} → ℕ → C → C
after n c = c

abbrev idf : {{X : Type 0}} → X → X
idf x = x

abbrev ap : {{A : Type 0}} → (A → ℕ) → A → ℕ
ap f a = f a

abbrev konst : {{C : Type 0}} → C → ℕ → C
konst c n = c

abbrev next : ℕ → ℕ
next n = suc n

late : ℕ → R → ℕ
late n r = let k : _ → _ → ℕ = λ q p. (after {{1}} (suc q) p).ap (λ y. assumption) zero in k n r

written : ℕ → R → ℕ
written n r = let k : _ → R → ℕ = λ q p. (after {{1}} (suc q) p).ap (λ y. assumption) zero in k n r
"
    );
    assert_eq!(nf(&src, "late"), nf(&src, "written"));
    for (argument, admitted) in [("zero", true), ("(zero zero)", false)] {
        let text = format!(
            "{src}
t : ℕ → P → ℕ
t n v = let q = idf _ in let p = idf _ in let c = idf _ in
    let y : ℕ = after {{0}} (suc q) p zero {argument} in
    let e : Eq p (konst c) = rf in
    let o : ℕ = ap (λ (c, record {{ a = a }}). a) (n, v) in
    let e : Eq c next = rf in let e : Eq q zero = rf in o
"
        );
        let status = with(&text, |c| c.decls.last().expect("t").status);
        let is = if admitted {
            Status::Admitted
        } else {
            Status::Rejected
        };
        assert_eq!(status, is, "{argument}");
    }
}

/// A tactic in a step that nothing can put off does not refuse for a wait (`vain`). A step that a recursive call wakes is held to the case that it stands in (`woken`). What is no
/// type is refused once its own type is known (`value`). A step waits below a tactic's list as anywhere (`listed`).
#[test]
fn a_step_beside_tactics_and_recursive_calls() {
    let src = format!(
        "{NAT}
data Tag (n : ℕ) : Type 0 where

data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

record At (n : ℕ) : Type 0 where
  b : Bool

record R : Type 1 where
  go : {{n : ℕ}} → At n → Tag n → Bool

abbrev at : (n k : ℕ) → Bool → At n
at n k b = record {{ b = b }}

abbrev idf : {{X : Type 0}} → X → X
idf x = x

abbrev after {{ℓ}} : {{C : Type ℓ}} → ℕ → C → C
after n c = c

abbrev call : {{A : Type 0}} {{T : Type 1}} {{C : Type 0}} → (A → T → C → Bool) → ℕ → A → T → C → Bool
call f n a t c = f a t c

abbrev both : {{A B : Type 0}} → (A → B) → A → B
both f a = f a

abbrev next : ℕ → ℕ
next n = suc n

abbrev with : {{A B : Type 0}} (n : ℕ) → (A → B → At n) → A → B → At n
with n f a b = f a b

vain : (x y : ℕ) (e : Path ℕ x y) (b : Bool) (t : Tag x) → R → Bool
vain x y e b t r = let h = idf _ in
    let k : Bool = call (λ a p c. (after {{1}} (suc a) p).go (rw e (at y (suc c) assumption)) t) (suc h) x r x in
    let e2 : Eq h zero = rf in k

woken : ℕ → At zero → ℕ → ℕ
woken zero v m = zero
woken (suc n) v m = elim m [ zero ↦ zero | suc k ↦ let q = idf _ in let p = idf _ in
    let y : ℕ = after {{0}} (suc q) p m in
    let e : Eq p next = rf in
    let o : ℕ = woken n v (both (λ (c, record {{ b = b }}). c) (n, v)) in
    let e2 : Eq q zero = rf in y ]

value : ℕ → ℕ
value n = both (λ (x, p). let f : Tag x → p → ℕ = λ a b. zero in zero) (n, n)

listed : (x y : ℕ) (e : Path ℕ x y) → At x → At x
listed x y e r = assumption (idf {{X = At x}} (rw e (with y (λ c p. at y y (after {{0}} (suc c) p).b) x r)))
"
    );
    let (_, verdicts) = check(&src);
    let last = &verdicts[verdicts.len() - 4..];
    let kinds = Vec::from_iter(last.iter().map(|it| it.2.clone()));
    let refused = [Some(EK::ScrutineeInCase), Some(EK::ExpectedType), None];
    assert_eq!((last[0].1, &kinds[1..]), (Status::Admitted, &refused[..]));
    assert_eq!(last[3].1, Status::Admitted);
}

/// No step waits in a call's own task: refused there, the call is made in place, where the level comes first and `assumption` waits for the type of `q`.
#[test]
fn no_step_waits_in_the_task_of_a_call() {
    let src = format!(
        "{NAT}
record One {{π}} : Type π where

record R : Type 0 where
  q : Bool

record At (n : ℕ) : Type 0 where
  it : Bool

record Out {{π}} (n : ℕ) : Type 0 where
  it : Bool

abbrev one : One {{0}} → ℕ
one o = zero

abbrev after : {{C : Type 0}} → ℕ → C → C
after n c = c

abbrev at : (n k : ℕ) → Bool → At n
at n k b = record {{ it = b }}

abbrev out {{π}} : {{T C : Type 0}} (n m : ℕ) → (One {{π}} → T → C → At m) → T → C → Out {{π}} n
out n m f t c = record {{ it = (f record {{}} t c).it }}

t : (x y : ℕ) (e : Path ℕ x y) (b : Bool) → R → Out {{0}} x
t x y e b r = rw e (out y x (λ o p c. let q = (after (one o) p).q in rw e (at y (suc c) assumption)) r x)
"
    );
    assert_eq!(nf(&src, "t"), "λ x y e b r. record {it = r.q}");
}

/// Spec §4.5: an application checked against a determined type looks ahead — its head's result
/// type meets that type — when an argument that can only be checked (a λ whose body is a tuple)
/// is about to meet an undetermined one; in synthesis position, or where the rest of the type
/// depends on an argument not yet elaborated, nothing is compared early and the old order stands.
#[test]
fn a_checked_application_hears_of_its_expected_type_before_its_arguments() {
    const LISTS: &str = "
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  []  : List A
  ◌∷◌ : A → List A → List A

abbrev mapL : {A B : Type 0} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs
";
    // B := ℕ × ℕ from the signature's result, before the λ is read
    let src = format!(
        "{NAT}{LISTS}
abbrev diag : List ℕ → List (ℕ × ℕ)
diag xs = mapL (λ n. (n , n)) xs

abbrev two : ℕ
two = elim (diag (zero ∷ [])) [ [] ↦ zero | p ∷ _ ↦ suc (suc p.0) ]
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    // in synthesis position (an unannotated `let`) nothing reaches the λ early, and here nothing does later
    let src = format!(
        "{NAT}{LISTS}
abbrev diag : List ℕ → List (ℕ × ℕ)
diag xs = let r = mapL (λ n. (n , n)) xs in []
"
    );
    let (ok, v) = check(&src);
    assert!(!ok, "{v:?}");
    let d = v.iter().find(|(n, ..)| n == "diag").expect("diag");
    assert_eq!(
        (d.1, d.2.clone()),
        (Status::Rejected, Some(EK::ExpectedRecord)),
        "{v:?}"
    );
    // a first walk (the hole at `?A`) STOPS at `n`, which the rest of the type mentions; the
    // later λ walks again from its own position, past `n`, and settles `B` — the declaration
    // has holes but its tuple is accepted (before §4.5 looked ahead: rejected at the tuple)
    let src = format!(
        "pub {NAT}
abbrev pub P : ℕ → Type 0
P zero = ℕ
P (suc _) = ℕ

abbrev pub two' : {{A B : Type 0}} → A → (n : ℕ) → P n → (ℕ → B) → A × B
two' a n v g = (a , g n)

abbrev pub «use» : ℕ × (ℕ × ℕ)
«use» = two' ? zero (suc zero) (λ m. (m , m))
"
    );
    let (ok, v) = check(&src);
    assert!(!ok, "{v:?}");
    let d = v.iter().find(|(n, ..)| n == "use").expect("use");
    assert_eq!((d.1, d.2.clone()), (Status::HasHoles, None), "{v:?}");
}

/// Whether an argument's type is determined (`Elab::determined`) is asked with solved LEVELS read through to their solutions. In `t` the level of `T` is solved to the level of
/// `S`, which is still open when the `elim` is met. So the `elim` waits, the application looks ahead to its expected type, and that decides the level. Were the
/// solved level taken for determined, the `elim` would be checked at once, at a type that mentions an open level, and be refused.
#[test]
fn a_level_that_is_solved_to_an_open_one_leaves_an_arguments_type_undetermined() {
    let src = format!(
        "{NAT}
data Ph {{α}} : Type 0 where
  ph : Ph

mk {{γ}} : Ph {{γ}}
mk = ph

data Same (x : Type 0) : Type 0 → Type 1 where
  same : Same x x

idr : {{A : Type 0}} → Same A A
idr = same

k : {{S T : Type 0}} → S → T → Same S T → T → T
k s t e r = r

t : ℕ → Ph {{0}}
t x = k mk mk idr (elim x [ zero ↦ ph | suc m ↦ ph ])
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
}

/// `b14`, a type of fourteen doubling `let`s: as a tree it is past the bound under which `Elab::determined` reads a type back plainly.
fn a_type_that_is_large_as_a_tree() -> String {
    let lets: String = (1..=14)
        .map(|i| format!("let b{i} : Type 0 = b{} → b{} in ", i - 1, i - 1))
        .collect();
    format!("let b0 : Type 0 = ℕ in {lets}")
}

/// The same where the argument's type is large as a tree, so that it is read back as a graph: there the look itself reads the solved level
/// through, since the read-back writes a level as the value holds it.
#[test]
fn a_level_that_is_solved_to_an_open_one_is_read_through_in_a_type_read_as_a_graph() {
    let src = format!(
        "{NAT}
data Ph {{α}} : Type 0 where
  ph : Ph

mk {{γ}} : Ph {{γ}}
mk = ph

data Same (x : Type 0) : Type 0 → Type 1 where
  same : Same x x

idr : {{A : Type 0}} → Same A A
idr = same

k : {{S T : Type 0}} (B : Type 0) → S → T → Same S T → (B → T) → T
k B s t e r = t

t : ℕ → Ph {{0}}
t x = {}k b14 mk mk idr (elim x [ zero ↦ λ _. ph | suc m ↦ λ _. ph ])
",
        a_type_that_is_large_as_a_tree()
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
}

/// In a type that is read back as a graph, a `where`-bound function stays folded, as a definition does. Looked through, `W 24 e` would be computed: 2²⁴ leaves, and
/// the step limit.
#[test]
fn a_where_function_stays_folded_in_a_type_read_as_a_graph() {
    let depth = format!("{}zero{}", "suc (".repeat(24), ")".repeat(24));
    let src = format!(
        "{NAT}
data Pa : Type 0 where
  e : Pa
  l : Pa → Pa
  r : Pa → Pa

data Q : Pa → Type 0 where
  q : {{p : Pa}} → Q p

app : (B P : Type 0) → (B → P) → ℕ → ℕ
app B P p n = n

t : ℕ → ℕ
t x = {}app b14 (W ({depth}) e → ℕ) (elim x [ zero ↦ λ _ _. zero | suc m ↦ λ _ _. m ]) zero
  where
    W : ℕ → Pa → Type 0
    W zero k = Q k
    W (suc m) k = W m (l k) → W m (r k)
",
        a_type_that_is_large_as_a_tree()
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
}

/// Spec §4.5: an application that looks ahead meets its expected type once. `B` and `C` are two definitions with the same 2⁸ leaves, so
/// `R ?X (B … p)` and `R (ℕ × ℕ) (C … p)` can only be told equal unfolded. The λ in `test` makes `use` look ahead, and the `pair` in `control`
/// does not. Were the type of `use p (λ n. (n , n))` compared with the expected type again after the arguments, `test` would take twice the steps
/// of `control`. In the second text the look-ahead's comparison waits for `around`'s omitted `{k}`, and nothing is solved before the mode switch.
#[test]
fn an_application_that_looks_ahead_meets_its_expected_type_once() {
    let depth = format!("{}zero{}", "suc (".repeat(8), ")".repeat(8));
    let common = format!(
        "pub {NAT}
abbrev pub dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pub add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

pub data R (X Y : Type 0) : Type 0 where
  mk : R X Y

pub data E : ℕ → Type 0 where
  mkE : (k : ℕ) → E k

abbrev pub B : ℕ → ℕ → (ℕ → Type 0) → Type 0
B zero k p = p k
B (suc n) k p = B n (dbl k) p × B n (suc (dbl k)) p

abbrev pub C : ℕ → ℕ → (ℕ → Type 0) → Type 0
C zero k p = p k
C (suc n) k p = C n (add k k) p × C n (suc (add k k)) p

abbrev pub pair : ℕ → ℕ × ℕ
pair n = (n , n)

abbrev pub «use» : {{X : Type 0}} (p : ℕ → Type 0) → (ℕ → X) → R X (B ({depth}) zero p)
«use» p f = mk
"
    );
    let holds_at_once = format!(
        "{common}
abbrev pub test : (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) zero p)
test p = «use» p (λ n. (n , n))
  where
    idle : ℕ
    idle = zero

abbrev pub control : (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) zero p)
control p = «use» p pair
  where
    idle : ℕ
    idle = zero
"
    );
    let waits = format!(
        "{common}
abbrev pub around : {{k : ℕ}} (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) k p) → E k → ℕ
around p r e = zero

abbrev pub test : (p : ℕ → Type 0) → ℕ
test p = around p («use» p (λ n. (n , n))) (mkE zero)

abbrev pub control : (p : ℕ → Type 0) → ℕ
control p = around p («use» p pair) (mkE zero)
"
    );
    for src in [holds_at_once, waits] {
        let (test, control) = with(&src, |c| {
            assert!(c.accepted(), "{:?}", verdicts(c));
            let steps = |n: &str| {
                let d = c.decls.iter().find(|d| d.name == n).expect("declared");
                d.steps.elaboration + d.steps.kernel
            };
            (steps("test"), steps("control"))
        });
        assert!(
            control > 1_000 && test < control + control / 4,
            "looking ahead: {test} steps; not looking ahead: {control}"
        );
    }
}

#[test]
fn holes_report_goals_and_do_not_admit() {
    let src = format!(
        "{NAT}
abbrev f : ℕ → Bool → ℕ
f n b = suc ?here

abbrev g : ℕ
g = f zero true
"
    );
    let (f, g, accepted) = with(&src, |c| {
        let pick = |n: &str| c.decls.iter().find(|d| d.name == n).unwrap().clone();
        (pick("f"), pick("g"), c.accepted())
    });
    assert_eq!(f.status, Status::HasHoles);
    assert_eq!(f.goals.len(), 1);
    assert_eq!(f.goals[0].name.as_deref(), Some("here"));
    assert_eq!(f.goals[0].goal_text(), "ℕ");
    assert_eq!(f.goals[0].context_text(), "n : ℕ\nb : Bool");
    // g depends on f, which the kernel never saw: not checked, and its report names f
    assert_eq!(g.status, Status::Skipped);
    assert_eq!(g.errors[0].kind, EK::DependsOnUnadmitted);
    assert_eq!(g.depends_on_unadmitted, vec!["f".to_string()]);
    assert_eq!(g.signature, crate::report::Signature::Admitted);
    assert_eq!(f.signature, crate::report::Signature::Admitted);
    assert_eq!(f.goals[0].id, "f/?0");
    assert!(!accepted);
}

/// What antt prints of a name with a `_` in an atom is that name, and reads back: in a goal's context, in a normal form
/// with the mark that tells a second variable apart, from `antt type` asked by the name as it is written, and in what antt derives for it.
#[test]
fn a_name_with_an_underscore_in_an_atom_is_printed_as_it_is_written() {
    let goal = format!("{NAT}\nabbrev t : ℕ → ℕ → ℕ\nt = λ max_len. λ max. ?\n");
    let context = with(&goal, |c| {
        let d = c.decls.iter().find(|d| d.name == "t").unwrap();
        d.goals[0].context_text()
    });
    assert_eq!(context, "max_len : ℕ\nmax : ℕ");
    // (two variables of one name: the mark goes inside the atom, and the print is a term that antt takes)
    let twice = |body: &str| format!("{NAT}\nabbrev k : ℕ → ℕ → ℕ\nk = {body}\n");
    let printed = nf(&twice("λ a_b. let f = a_b in λ a_b. f"), "k");
    assert!(printed.contains("a_b'"), "{printed}");
    assert_eq!(nf(&twice(&printed), "k"), printed);
    // (a declared name, asked after as it is written)
    let declared = format!("{NAT}\nabbrev max_len : ℕ → ℕ\nmax_len a_b = a_b\n");
    let (ty, bare) = with(&declared, |c| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        (
            c.type_of("max_len", stack).ok(),
            c.type_of("max◌len", stack).ok(),
        )
    });
    assert_eq!((ty.as_deref(), bare), (Some("ℕ → ℕ"), None));
    // (and the other way about: the operator is not found by the atom's spelling)
    let operator = format!("{NAT}\nabbrev max◌len : ℕ → ℕ\nmax◌len n = n\n");
    let (bare, atom) = with(&operator, |c| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        (
            c.type_of("max◌len", stack).ok(),
            c.type_of("max_len", stack).ok(),
        )
    });
    assert_eq!((bare.as_deref(), atom), (Some("ℕ → ℕ"), None));
    // (antt derives names out of the type's, the constructors' and the fields' names)
    let derived = "data my_nat : Type 0 where\n  z_0 : my_nat\n  s_1 : (p_q : my_nat) → my_nat\n\n\
                   my_nat-isSet : IsSet my_nat\nmy_nat-isSet = my_nat.set_by_fields\n";
    let said = with(derived, |c| {
        (c.stopped
            .iter()
            .chain(c.decls.iter().flat_map(|d| &d.errors)))
        .map(|e| e.message.finding().to_string())
        .collect::<Vec<_>>()
    });
    assert_eq!(said, [""; 0]);
}

/// A goal's context listing is linear in the context's depth: eight times the binders, about
/// eight times the time to report the hole under them (measured ≈7× in this profile) — not
/// sixty-four, which it was while each line copied the scope's whole name table and searched the
/// surface slots for its level. Bound ×24 against timer noise on a shared machine; the content
/// is checked too.
#[test]
fn a_goal_under_many_binders_is_reported_in_linear_time() {
    fn src(n: usize) -> String {
        let pis: String = (0..n).map(|i| format!("(x{i} : ℕ) → ")).collect();
        let lams: String = (0..n).map(|i| format!("λ x{i}. ")).collect();
        format!("{NAT}\nabbrev t : {pis}ℕ\nt = {lams}?\n")
    }
    // (the fastest of three: the machine is shared)
    fn time(n: usize) -> (std::time::Duration, crate::elab::Goal) {
        let s = src(n);
        (0..3)
            .map(|_| {
                let start = super::OnCpu::start();
                let goal = with(&s, |c| {
                    let d = c.decls.iter().find(|d| d.name == "t").unwrap();
                    assert_eq!(d.status, Status::HasHoles);
                    d.goals[0].clone()
                });
                (start.elapsed(), goal)
            })
            .min_by_key(|r| r.0)
            .expect("three runs")
    }
    let (small, g) = time(1000);
    assert_eq!(g.goal_text(), "ℕ");
    assert_eq!(g.context_text().lines().count(), 1000);
    assert!(
        g.context_text().starts_with("x0 : ℕ\nx1 : ℕ\n"),
        "{}",
        &g.context_text()[..40]
    );
    let (large, g) = time(8000);
    assert_eq!(g.context_text().lines().count(), 8000);
    // (a 30 ms floor for timer noise: with it the bound is 0.72 s at the least, and the quadratic
    // regression this guards read 1.8 s at 8000; load is answered by taking the fastest of three)
    let floor = std::time::Duration::from_millis(30);
    assert!(
        large < small.max(floor) * 24,
        "[needs a calm machine] reporting a goal under 8000 binders took {large:?} against {small:?} under 1000: not linear"
    );
}

/// Two projections of a 70-argument spine with two implicits in it differ in their names: the refusal shows both, and says what each `?N` is.
#[test]
fn two_projections_of_a_long_spine_differ_in_their_names() {
    let n = 70;
    let hty: String = "U → ".repeat(n) + "R";
    let args = |a: &str, b: &str, last: &str| {
        let mut v: Vec<String> = vec!["u".into(); n];
        v[0] = a.into();
        v[67] = b.into();
        format!("W (h {}).{last}", v.join(" "))
    };
    let src = format!(
        "data U : Type 0 where\n  u : U\n\nrecord R : Type 0 where\n  p : U\n  q : U\n\n\
         abbrev f : (W : U → Type 0) (h : {hty}) {{a b : U}} → {} → {}\nf = λ W h x. x\n\n\
         abbrev test : (W : U → Type 0) (h : {hty}) → {} → {}\ntest = λ W h x. f W h x\n",
        args("a", "b", "p"),
        args("a", "b", "p"),
        args("u", "u", "q"),
        args("u", "u", "p"),
    );
    let (status, msg) = with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "test").unwrap();
        (
            d.status,
            d.errors
                .first()
                .map(|e| e.message.finding())
                .unwrap_or_default(),
        )
    });
    assert_eq!(status, Status::Rejected);
    assert!(msg.contains(".p") && msg.contains(".q"), "{msg}");
    assert!(
        msg.contains("`?1` is the implicit argument {b} of `f`"),
        "{msg}"
    );
}

#[test]
fn errors_are_located_and_named() {
    // each declaration below is rejected for the reason its name says; the rest of the file
    // goes on
    let src = format!(
        "{NAT}
abbrev id {{ℓ}} : (A : Type ℓ) → A → A
id A x = x

abbrev implicitRequired : ℕ
implicitRequired = id ℕ zero

abbrev typeMismatch : Bool
typeMismatch = id {{0}} ℕ zero

abbrev constructorOfWrongType : ℕ
constructorOfWrongType = true

abbrev expectedFunctionType : ℕ
expectedFunctionType = id {{0}} ℕ zero zero

data notStrictlyPositive : Type 0 where
  mk : (notStrictlyPositive → ℕ) → notStrictlyPositive

data universeTooSmall : Type 0 where
  big : Type 0 → universeTooSmall

abbrev fine : ℕ
fine = id {{0}} ℕ zero
"
    );
    let v = with(&src, verdicts);
    let kind_of = |n: &str| {
        v.iter()
            .find(|(m, ..)| m == n)
            .unwrap_or_else(|| panic!("{n}: {v:?}"))
            .2
            .clone()
    };
    // an omitted level argument is a level metavariable (spec §5.5), determined here by the
    // universe of the written type argument: `id ℕ zero` is admitted — no error
    assert_eq!(kind_of("implicitRequired"), None);
    assert_eq!(
        v.iter()
            .find(|(m, ..)| m == "implicitRequired")
            .map(|d| d.1),
        Some(Status::Admitted)
    );
    assert_eq!(kind_of("typeMismatch"), Some(EK::TypeMismatch));
    assert_eq!(
        kind_of("constructorOfWrongType"),
        Some(EK::ConstructorOfWrongType)
    );
    assert_eq!(
        kind_of("expectedFunctionType"),
        Some(EK::ExpectedFunctionType)
    );
    assert_eq!(
        kind_of("notStrictlyPositive"),
        Some(EK::NotStrictlyPositive)
    );
    // a level error the elaborator leaves to the kernel comes back with the kernel's kind
    assert_eq!(
        kind_of("universeTooSmall"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::InvalidSignature))
    );
    assert_eq!(kind_of("fine"), None);
    assert_eq!(
        v.iter().filter(|(_, s, _)| *s == Status::Admitted).count(),
        5
    ); // ℕ, Bool, id, implicitRequired, fine
}

/// A scope error rejects its own declaration group and the file goes on: the group's names
/// are entered unadmitted, so a later use is "depends on unadmitted" rather than "not in
/// scope", and unrelated later declarations are admitted. A parse error still stops the file.
#[test]
fn a_scope_error_rejects_its_group_and_the_file_goes_on() {
    let src = format!(
        "{NAT}\nabbrev one : ℕ\none = suc zer\n\nabbrev two : ℕ\ntwo = suc one\n\nabbrev three : ℕ\nthree = suc (suc (suc zero))\n"
    );
    let (v, stopped) = with(&src, |c| {
        (verdicts(c), c.stopped.as_ref().map(|e| e.kind.clone()))
    });
    assert_eq!(stopped, None);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    assert_eq!(kind_of("one"), Some(EK::Scope), "{v:?}");
    assert_eq!(kind_of("two"), Some(EK::DependsOnUnadmitted), "{v:?}");
    assert_eq!(kind_of("three"), None, "{v:?}");
    // a parse error stops the file where it is
    let src = format!("{NAT}\none : ℕ\none = suc (zero\n\ntwo : ℕ\ntwo = zero\n");
    let (n, stopped) = with(&src, |c| {
        (c.decls.len(), c.stopped.as_ref().map(|e| e.kind.clone()))
    });
    assert_eq!(stopped, Some(EK::Layout)); // the unclosed bracket is caught by layout
    assert_eq!(n, 0);
    // inside a mutual block there is no per-member recovery: the block is refused whole — the
    // member the error is in rejected with it, the others "not checked" — and the file goes on
    let src = format!(
        "{NAT}\nabbrev mutual\n  ev : ℕ → ℕ\n  ev n = nope\n  od : ℕ → ℕ\n  od n = ev n\n\nabbrev two : ℕ\ntwo = zero\n"
    );
    let (stopped, v, od) = with(&src, |c| {
        let od = c.decls.iter().find(|d| d.name == "od").map(|d| {
            (
                d.status,
                d.errors.len(),
                d.notes.first().map(|(_, m)| m.clone()),
            )
        });
        (c.stopped.as_ref().map(|e| e.kind.clone()), verdicts(c), od)
    });
    assert_eq!(stopped, None, "{v:?}");
    assert_eq!(kind_of_in(&v, "ev"), Some(EK::Scope), "{v:?}");
    assert_eq!(
        od,
        Some((
            Status::Rejected,
            0,
            Some("refused with its `mutual` block: see `ev`".into())
        )),
        "{v:?}"
    );
    assert_eq!(kind_of_in(&v, "two"), None, "{v:?}");
    // a name in an anonymous module clashing with the enclosing block: one error, at the name
    let src = format!(
        "{NAT}\nabbrev x : ℕ\nx = zero\n\nmod _ (n : ℕ) where\n  abbrev x : ℕ\n  x = n\n\nabbrev y : ℕ\ny = x\n"
    );
    let (v, stopped) = with(&src, |c| (verdicts(c), c.stopped.clone()));
    let scope_errs = v.iter().filter(|(_, _, k)| *k == Some(EK::Scope)).count();
    assert_eq!((scope_errs, stopped.map(|e| e.kind)), (1, None), "{v:?}");
    // a duplicate data declaration enters nothing: the first one's constructors still synthesize
    let src = format!("{NAT}{NAT}\nabbrev two : ℕ\ntwo = let x = suc zero in suc x\n");
    let v = with(&src, verdicts);
    assert_eq!(v.last().unwrap().2, None, "{v:?}");
    // a constructor that its data type declares twice is entered once: a later use has one candidate of
    // that type, and depends on the rejected type
    let src = "data D : Type 0 where\n  c : D\n  c : D\n\nabbrev x : D\nx = c\n";
    let v = with(src, verdicts);
    assert_eq!(kind_of_in(&v, "D"), Some(EK::Scope), "{v:?}");
    assert_eq!(kind_of_in(&v, "x"), Some(EK::DependsOnUnadmitted), "{v:?}");
    // a group failing because it redeclares an enclosing module's parameter enters nothing: the
    // parameter stays what the name means inside, and outside it is not in scope
    let src = format!(
        "{NAT}\nmod _ (p : ℕ) where\n  abbrev p : ℕ\n  p = zero\n  abbrev r : ℕ\n  r = p\n\nabbrev q : ℕ\nq = p\n"
    );
    let v = with(&src, verdicts);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    assert_eq!(
        (kind_of("p"), kind_of("q")),
        (Some(EK::Scope), Some(EK::Scope)),
        "{v:?}"
    );
    // a scope-rejected level-parametrized name used with its levels: depends-on-unadmitted
    let src = "data L {ℓ} (A : Type ℓ) : Type ℓ where\n  mk : Bogus → L A\n\nabbrev h {ℓ} : (A : Type ℓ) → L {ℓ} A → L {ℓ} A\nh A l = l\n";
    let v = with(src, verdicts);
    assert_eq!(
        v.iter().find(|(n, ..)| n == "h").unwrap().2,
        Some(EK::DependsOnUnadmitted),
        "{v:?}"
    );
    // a constructor of a REJECTED data type under an undetermined expected type depends on that
    // type — it is not told to supply the type it is checked against (which would not help)
    let src = "data ℕ : Type 0 where\n  zero : ℕ\ndata K : Type 0 where\n  mk : {B : Type 0} → B → K\nabbrev id : {A : Type 0} → A → A\nid a = a\nabbrev f1 : ℕ\nf1 = let p = id (mk zero) in zero\n";
    let v = with(src, verdicts);
    assert_eq!(
        v.iter().find(|(n, ..)| n == "f1").unwrap().2,
        Some(EK::DependsOnUnadmitted),
        "{v:?}"
    );
}

/// A deeply nested constructor spine (and nested applications) elaborates in linear time and
/// memory: the argument of each application is passed to the codomain lazily, as the kernel's
/// own checker does. Evaluating it strictly at every level is quadratic — 20,000-deep takes
/// more than 6 GB; here 50,000-deep takes a fraction of a
/// second.
#[test]
fn nested_arguments_are_linear() {
    let n = 50_000;
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ\nf n = n\n\nabbrev deep : ℕ\ndeep = {}zero{}\n\nabbrev deeper : ℕ\ndeeper = {}zero{}\n",
        "suc (".repeat(n),
        ")".repeat(n),
        "f (suc (".repeat(n / 2),
        "))".repeat(n / 2),
    );
    let started = super::OnCpu::start();
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(20),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
    // the same through an implicit position given by name (the named argument shallow, the nesting
    // in the explicit one: a phantom implicit `g : {{x : ℕ}} → ℕ` to nest inside is no longer a legal
    // signature — spec §4.11 — and nesting inside a non-phantom one costs its size in typing at
    // every level by necessity)
    let n = 20_000;
    let src = format!(
        "{NAT}\nabbrev g : {{A : Type 0}} → A → A\ng {{A = B}} y = y\n\nabbrev deep : ℕ\ndeep = {}zero{}\n",
        "g {A = ℕ} (".repeat(n),
        ")".repeat(n),
    );
    let started = super::OnCpu::start();
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(20),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
}

/// `antt check` on deeply nested SURFACE binders is linear in the nesting depth, as the core
/// front end is. Four things were each quadratic in it: an expression's span found by walking
/// its right spine (the scope checker asks once per node), the elaboration context's map from
/// surface to kernel indices copied at every binder (in live memory too: gigabytes for 20,000
/// nested Π binders), name resolution comparing a global's name with every enclosing binder
/// (which the shape `globals` — seven global names under each binder, four times as deep —
/// isolates), and the eliminations deferred on a carried boundary copied at every binder (in live
/// memory too). The last four shapes are λ nests: `face` in a system's
/// only component, where no boundary is carried, `later` in a system's second component, `path`
/// under a path λ and `case` in a path constructor's case. Between them the last three carry every
/// kind of item that an elimination is deferred on. Their boundaries are written out,
/// not named by a definition `g`. To compare the nest with `g`, conversion applies both to one more
/// variable at every binder, so `g y0 … yk` comes to have as many arguments as the nest is deep.
/// Where one of them is a dimension, as under `path`'s λ, two of the kernel's assertions read all
/// of them each time one is added or the two sides are compared (`Ev::glued_frames`,
/// `Ev::assert_head_form_here`). Every build does so however many there are, and
/// that costs the square of the depth: with `g`, `path` measured 8–9× on an idle core, in a build with
/// debug assertions, and went past the bound on a busy one.
/// Ten right-nested shapes, each checked at depth n and 4n: four times the binders may cost at
/// most 10× the time — linear measures 2–6× here; the copying, put back on purpose for one kind of
/// item at a time, 12× and up — each the best of three runs, to stand clear of a shared machine's
/// noise.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn nested_binders_are_linear() {
    fn program(shape: &str, n: usize) -> String {
        let names =
            |sep: &str, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(sep);
        let body = match shape {
            "arrow" => format!("abbrev T : Type 0\nT = {}N", "N → ".repeat(n)),
            "pi" => format!(
                "abbrev T : Type 0\nT = {} → N",
                names(" → ", &|i| format!("(y{i} : N)"))
            ),
            "group" => format!(
                "abbrev T : Type 0\nT = ({} : N) → N",
                names(" ", &|i| format!("y{i}"))
            ),
            "lam" => format!(
                "abbrev t : {}N\nt = {}z",
                "N → ".repeat(n),
                names("", &|i| format!("λ y{i}. "))
            ),
            "let" => format!(
                "abbrev t : N\nt = {}z",
                names("", &|i| format!("let y{i} : N = z in "))
            ),
            "globals" => format!(
                "abbrev t : N\nt = {}z",
                names("", &|i| format!(
                    "let y{i} : N = s (s (s (s (s (s (s z)))))) in "
                ))
            ),
            "face" => format!(
                "abbrev t : (i : 𝕀) → [ i = 0 ] → {}N\nt i = [ i = 0 ↦ {}z ]",
                "N → ".repeat(n),
                names("", &|i| format!("λ y{i}. "))
            ),
            "later" | "path" | "case" => {
                let (ty, nest) = (
                    format!("{}N", "N → ".repeat(n)),
                    format!("{}z", names("", &|i| format!("λ y{i}. "))),
                );
                match shape {
                    "later" => format!(
                        "abbrev t : (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → {ty}\n\
                         t i = [ i = 0 ↦ ({nest}) | i = 1 ↦ ({nest}) ]"
                    ),
                    "path" => format!(
                        "abbrev t : (i : 𝕀) → ({ty}) [ i = 0 ↦ ({nest}) | i = 1 ↦ ({nest}) ]\n\
                         t = λ i. {nest}"
                    ),
                    _ => format!(
                        "data S : Type 0 where\n  base : S\n  \
                         loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
                         abbrev t : S → {ty}\nt base = {nest}\nt (loop i) = {nest}"
                    ),
                }
            }
            _ => unreachable!(),
        };
        format!("data N : Type 0 where\n  z : N\n  s : N → N\n\n{body}\n")
    }
    fn best_of_three(shape: &str, n: usize) -> std::time::Duration {
        let src = program(shape, n);
        (0..3)
            .map(|_| {
                let src = src.clone();
                let started = super::OnCpu::start();
                let (ok, v) = check(&src);
                let took = started.elapsed();
                assert!(ok, "{shape} {n}: {v:?}");
                took
            })
            .min()
            .expect("three runs")
    }
    for (shape, n) in [
        ("arrow", 2_500),
        ("pi", 2_500),
        ("group", 2_500),
        ("lam", 2_500),
        ("let", 2_500),
        ("globals", 10_000),
        ("face", 2_500),
        ("later", 2_500),
        ("path", 2_500),
        ("case", 2_500),
    ] {
        let (small, large) = (best_of_three(shape, n), best_of_three(shape, 4 * n));
        assert!(
            large < small * 10,
            "[needs a calm machine] {shape}: depth {n} took {small:?} but depth {} took {large:?} — more than 10×, so not linear",
            4 * n
        );
    }
}

/// A λ against a dependent function type over the interval instantiates the codomain in the
/// extended interval scope (the dimension variable exists only there).
#[test]
fn lambda_over_the_interval() {
    let src = format!(
        "{NAT}\nabbrev line : (P : 𝕀 → Type 0) → ((i : 𝕀) → P i) → (i : 𝕀) → P i\nline P f = λ i. f i\n\nabbrev k : (i j : 𝕀) → ℕ\nk = λ i j. zero\n"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
}

/// Shared binder types `(x y : A)` are elaborated once per name with the numbering the type was
/// scoped in, in every telescope that can hold them: Π, ×, typed λ, constructor fields, the
/// arguments of an infinitary field, and recursive fields.
#[test]
fn shared_binder_types_in_every_telescope() {
    let src = format!(
        "{NAT}
abbrev S : (A B : Type 0) → Type 0
S A B = (x y : A) × B

abbrev s : S ℕ Bool
s = (zero , suc zero , true)

abbrev pick : (A B : Type 0) → A → A → B → A
pick A B = λ (a b : A) (c : B). b

abbrev p : ℕ
p = pick ℕ Bool zero (suc zero) true

data Two (A B : Type 0) : Type 0 where
  two : (x y : A) (z : B) → Two A B
  node : (l r : Two A B) → Two A B
  inf : (f : (m n : A) → Two A B) → Two A B

abbrev t : Two ℕ Bool
t = node (two zero (suc zero) true) (inf (λ m n. two m n false))
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(
        with(&src, |c| c.normal_form("S")).ok().as_deref(),
        Some("λ A B. A × A × B")
    );
    assert_eq!(nf(&src, "p"), "suc zero");
}

/// Implicit positions are the head's skeleton positions, not binder names: a later Π whose
/// binder shares an implicit's name is explicit, and implicits are given in declaration order.
#[test]
fn implicit_arguments_are_positional() {
    let src = format!(
        "{NAT}
abbrev Endo : Type 1
Endo = (A : Type 0) → A → A

abbrev f : {{n : Type 0}} → n → (n : ℕ) → ℕ
f x m = m

abbrev u : ℕ
u = f {{n = Bool}} true zero

abbrev g : {{A : Type 0}} → A → Endo
g a = λ A x. x

abbrev w : ℕ
w = g {{A = Bool}} true ℕ (suc zero)

abbrev const : {{A B : Type 0}} → A → B → A
const a b = a

abbrev bad : ℕ
bad = const {{B = Bool}} {{A = ℕ}} zero true
"
    );
    let (ok, v) = check(&src);
    assert!(!ok);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    assert_eq!(kind_of("u"), None);
    assert_eq!(kind_of("w"), None);
    assert_eq!(kind_of("bad"), Some(EK::TypeMismatch));
    assert_eq!(nf(&src, "w"), "suc zero");
}

/// `{! e !}` records whether `e` fits without failing the declaration; a filled hole where a
/// type is synthesized takes its goal from the contents; a constructor of a plain data type
/// synthesizes; an implicit binder outside a signature's leading telescope is refused.
#[test]
fn probes_synthesis_and_implicit_placement() {
    let src = format!(
        "{NAT}
abbrev probe : ℕ
probe = {{! true !}}

abbrev viaLet : ℕ
viaLet = let k = suc zero in k

abbrev synthHole : ℕ
synthHole = let k = {{! suc zero !}} in k

abbrev T : Type 1
T = {{A : Type 0}} → A → A
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let get = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    assert_eq!(get("probe").status, Status::HasHoles);
    assert_eq!(get("probe").goals[0].goal_text(), "ℕ");
    assert!(
        get("probe").goals[0]
            .probe_error()
            .unwrap()
            .contains("not a constructor of"),
        "{:?}",
        get("probe").goals
    );
    assert_eq!(get("viaLet").status, Status::Admitted);
    assert_eq!(get("synthHole").status, Status::HasHoles);
    assert_eq!(get("synthHole").goals[0].goal_text(), "ℕ");
    assert_eq!(
        v.iter().find(|(m, ..)| m == "T").unwrap().2,
        Some(EK::Unsupported)
    );
}

const PATH: &str = "\
data Bool : Type 0 where
  true false : Bool

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : (A : Type ℓ) (a : A) → Path {ℓ} A a a
refl A a = λ i. a
";

/// The path library of the surface-syntax page §1.6, in the explicit language: extension types
/// become the kernel's path type, λ into a path type, path application, `hcom`, `coe` — and the
/// kernel computes with them (`sym refl` is `refl` at `Bool` definitionally; `coe` along a
/// constant line is the identity).
#[test]
fn paths_hcom_and_coe_go_through_the_kernel() {
    let src = format!(
        "{PATH}
abbrev ap {{ℓ}} : (A B : Type ℓ) (f : A → B) (x y : A) → Path {{ℓ}} A x y → Path {{ℓ}} B (f x) (f y)
ap A B f x y p = λ i. f (p i)

abbrev funext {{ℓ}} : (A B : Type ℓ) (f g : A → B) → ((x : A) → Path {{ℓ}} B (f x) (g x)) → Path {{ℓ}} (A → B) f g
funext A B f g h = λ i x. h x i

abbrev sym {{ℓ}} : (A : Type ℓ) (a b : A) → Path {{ℓ}} A a b → Path {{ℓ}} A b a
sym A a b p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev trans {{ℓ}} : (A : Type ℓ) (a b c : A) → Path {{ℓ}} A a b → Path {{ℓ}} A b c → Path {{ℓ}} A a c
trans A a b c p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]

abbrev transport {{ℓ}} : (A B : Type ℓ) → Path {{ℓ + 1}} (Type ℓ) A B → A → B
transport A B p a = coe 0 1 (i. p i) a

abbrev transport-refl : (b : Bool) → Path {{0}} Bool (transport {{0}} Bool Bool (refl {{1}} (Type 0) Bool) b) b
transport-refl b = refl {{0}} Bool b

abbrev sym-refl : Path {{0}} (Path {{0}} Bool true true) (sym {{0}} Bool true true (refl {{0}} Bool true)) (refl {{0}} Bool true)
sym-refl = refl {{0}} (Path {{0}} Bool true true) (refl {{0}} Bool true)

abbrev moved : Bool
moved = transport {{0}} Bool Bool (refl {{1}} (Type 0) Bool) false
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "moved"), "false");
    assert_eq!(
        with(&src, |c| c.ty("sym")).as_deref(),
        Some("(A : Type ℓ) → (a : A) → (b : A) → Path A a b → Path A b a")
    );
}

/// Boundaries: a λ into a path type whose endpoints are wrong is caught by the elaborator, which
/// compares the body's faces with the type's itself (`BoundaryMismatch` at the λ's body, s4 §4.4 as
/// built); a clause that binds the dimension as a PATTERN the same; an `hcom` tube
/// that disagrees with its cap is likewise the elaborator's (s4 §4.8 as built:
/// each tube compared with the cap at `j = r`).
#[test]
fn cubical_boundary_errors_are_the_elaborators() {
    let src = format!(
        "{PATH}
abbrev wrong : Path {{0}} Bool true false
wrong = λ i. true

abbrev wrongClause : Path {{0}} Bool true false
wrongClause i = true

abbrev cap : Path {{0}} Bool false true
cap = λ i. hcom 0 1 true [ i = 0 ↦ j. false | i = 1 ↦ j. true ]
"
    );
    let v = with(&src, verdicts);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    assert_eq!(kind_of("wrong"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("wrongClause"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("cap"), Some(EK::BoundaryMismatch));
}

/// Entering a `[φ]` binder assumes φ, however it is entered: silently before a λ or any term, a clause, a
/// Π codomain, a system against a partial type; a hole under a disjunctive face is a hole, not
/// a rejection; cofibration arguments; projection from a partial Σ where φ holds; a cubical
/// subtype as a hypothesis (a pretype domain).
#[test]
fn partial_types_assume_their_cofibration() {
    let src = format!(
        "{PATH}
abbrev T : Bool → Type 0
T b = Bool

abbrev pe : (i : 𝕀) → [ i = 0 ] → Bool
pe i = [ i = 0 ↦ true ]

abbrev lamO : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool → Bool
lamO i u = λ b. u

abbrev clauseO : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool
clauseO i u = u

abbrev dep : (p : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ] → Path {{0}} Bool (p i) (p 0)
dep p i = refl {{0}} Bool (p 0)

abbrev Q : (i : 𝕀) → [ i = 0 ] → T (pe i)
Q i = true

abbrev sysPsi : (B : 𝕀 → Type 0) (b : B 0) (φ : 𝔽) (i : 𝕀) → [ i = 0 ] → B i
sysPsi B b φ i = [ φ ∨ i = 0 ↦ b ]

abbrev G : (φ : 𝔽) → ([ φ ] → Bool) → [ φ ] → Bool
G φ u = u

abbrev cofArg : (i : 𝕀) → ([ i = 0 ] → Bool) → [ i = 0 ] → Bool
cofArg i u = G (i = 0) u

abbrev projP : (i : 𝕀) (u : [ i = 0 ] → Bool × Bool) → [ i = 0 ] → Bool
projP i u = u.0

abbrev subHyp : (a : Bool) (i : 𝕀) (s : Bool [ i = 0 ↦ a ]) → Bool
subHyp a i s = s

abbrev holeDisj : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
holeDisj i = [ i = 0 ∨ i = 1 ↦ ? ]

abbrev dep2 : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → B i
dep2 B b0 b1 i = [ i = 0 ↦ b0 | i = 1 ↦ b1 ]

abbrev dep2l : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → B i
dep2l B b0 b1 i = let x : B 0 = b0 in [ i = 0 ↦ x | i = 1 ↦ b1 ]

abbrev join : (i : 𝕀) (a : [ i = 0 ] → Bool) (b : [ i = 1 ] → Bool) → [ i = 0 ∨ i = 1 ] → Bool
join i a b = [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev two : (B : 𝕀 → Type 0) (b0 : B 0) (i j : 𝕀) → [ i = 0 ∨ i = 1 ] → [ j = 0 ] → B j
two B b0 i j = b0

abbrev TS : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Type 0
TS i = [ i = 0 ↦ Bool | i = 1 ↦ Bool ]

abbrev splitCod : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → TS i
splitCod i = [ i = 0 ↦ true | i = 1 ↦ false ]

abbrev splitCod1 : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → TS i
splitCod1 i = true

abbrev cofVar : (φ : 𝔽) (u : [ φ ] → Bool) → [ φ ] → Bool
cofVar φ u = G φ u
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    for d in &decls {
        if d.name == "holeDisj" {
            assert_eq!(d.status, Status::HasHoles, "{v:?}");
        } else {
            assert_eq!(
                d.status,
                Status::Admitted,
                "{}: {:?} {v:?}",
                d.name,
                d.errors
            );
        }
    }
}

/// A type under a disjunction may name a `let` whose value is still open. Read alike in every branch it stands, also with text that is dead in one, and the kernel has it when the
/// declaration ends. Read otherwise, or wrong, it is refused.
#[test]
fn a_type_under_a_disjunction_may_name_an_open_let() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata F : ℕ → Type 0 where\n  mk : (n : ℕ) → F n\n\n\
                data At : {n : ℕ} → F n → Type 0 where\n\n";
    let split = "[ i = 0 ↦ F (b 0) | j = 0 ↦ F (b i) ]";
    for (value, ty, term, status, kind) in [
        ("_", "F (b i)", "λ i j. mk (b i)", Status::Admitted, None),
        ("_", split, "λ i j. mk (b i)", Status::Admitted, None),
        ("?", "F (b i)", "?", Status::HasHoles, None),
        ("?", split, "?", Status::HasHoles, None),
        (
            "_",
            "([ i = 1 ] → F (b i)) → F (b i)",
            "λ i j u. mk (b i)",
            Status::Admitted,
            None,
        ),
        ("?", "At (x i) → F (b i)", "?", Status::HasHoles, None),
        (
            "?",
            "[ i = 0 ↦ F (b 1) | j = 0 ↦ F (b i) ]",
            "?",
            Status::Rejected,
            Some(EK::CannotInfer),
        ),
        (
            "?",
            "[ i = 0 ↦ F zero | j = 0 ↦ F (suc (b i)) ]",
            "?",
            Status::Rejected,
            Some(EK::BoundaryMismatch),
        ),
    ] {
        let src = format!(
            "{data}t : (g : 𝕀 → ℕ) → ((i : 𝕀) → F (g i)) → ℕ\nt g x =\n  let b : 𝕀 → ℕ = {value} in\n  \
             let h : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → {ty} = {term} in\n  let y : (i : 𝕀) → F (b i) = x in zero\n"
        );
        let t = with(&src, |c| c.decls.last().expect("t").clone());
        let found = (t.status, t.errors.first().map(|e| e.kind.clone()));
        assert_eq!(found, (status, kind), "{ty}: {:?}", t.errors);
    }
}

/// To see that something is open behind a `let` whose value is a call takes steps in proportion to the `let`s, though each doubles the one before.
#[test]
fn what_is_open_behind_doubling_lets_is_seen_at_once() {
    let lets: String = (1..=40)
        .map(|k| format!("  let n{k} : ℕ = add n{0} n{0} in\n", k - 1))
        .collect();
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata F : ℕ → Type 0 where\n\nadd : ℕ → ℕ → ℕ\nadd m n = m\n\n\
         t : ℕ\nt =\n  let b : 𝕀 → ℕ = ? in\n  let n0 : ℕ = b 0 in\n{lets}  \
         let h : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → F n40 → F (b i) = ? in zero\n"
    );
    let status = with(&src, |c| c.decls.last().expect("t").status);
    assert_eq!(status, Status::HasHoles);
}

/// A premise under a cofibration is elaborated in every branch and joined by a split; a face that
/// cannot hold yields the empty split without being elaborated (no evaluation outside a branch,
/// where the kernel's evaluator refuses an uncovered split); a TYPE that reads back differently
/// per branch is refused rather than silently taken from one branch; two written proof arguments
/// are both consumed.
#[test]
fn branches_are_joined_not_rechecked() {
    let src = format!(
        "{PATH}
data ℕ : Type 0 where
  zero : ℕ

abbrev Q : (i : 𝕀) → [ i = 0 ] → Type 0
Q i = [ i = 0 ↦ Bool ]

abbrev dead : (i : 𝕀) → [ i = 0 ] → Q i
dead i = [ i = 0 ↦ true | i = 1 ↦ zero ]

abbrev pappB : (f : 𝕀 → Bool) (p : (j : 𝕀) → Path {{0}} Bool (f j) (f j)) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Path {{0}} Bool (f i) (f i)
pappB f p i = p i

abbrev extB : (f : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (j : 𝕀) → Bool [ j = 0 ↦ f i | j = 1 ↦ f i ]
extB f i = λ j. f i

abbrev twoP : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool → Bool
twoP i j b = b

abbrev useP : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool
useP i j = twoP i j true

abbrev g : (i : 𝕀) → [ i = 0 ] → {{A : Type 0}} → A → A
g i {{A}} x = x

abbrev useG : Bool
useG = g 0 {{A = Bool}} true

abbrev letLam : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool
letLam i u = let v : [ i = 0 ] → Bool = u in v

abbrev letPre : (A : Type 0) (i : 𝕀) (a : A) → A
letPre A i a = let X = A [ i = 0 ↦ a ] in a

abbrev r1 : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → A [ i = 0 ↦ a ]
r1 A a i = a

abbrev not : Bool → Bool
not b = b

abbrev nest : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool
nest i j = twoP i j (not true)

infixr 3 ◌&&◌
abbrev ◌&&◌ : Bool → Bool → Bool
a && b = b

abbrev h : (i : 𝕀) → [ i = 0 ] → Bool → Bool
h i b = b

abbrev stale : (i : 𝕀) (x : Bool) → [ i = 0 ] → Bool → Bool
stale i x = λ o. h i x && o o

abbrev fi : (i : 𝕀) → [ i = 0 ] → {{A : Type 0}} → A → A
fi i x = x
"
    );
    let (decls, v, dead) = with(&src, |c| (c.decls.clone(), verdicts(c), held(c, "dead")));
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    // (text under a face that can never hold is not elaborated, ill-typed as here or not: the
    // kernel is handed `[]` for it, and a note at the text says so)
    assert_eq!(kind_of("dead"), None, "{v:?}");
    assert!(
        dead.contains("i = 1 ↦ []") && !dead.contains("zero"),
        "{dead}"
    );
    assert_eq!(
        notes_on(&src, &decls, "dead"),
        [(
            "zero".to_string(),
            dead_text_note("it reads `i = 0 ∧ i = 1`")
        )]
    );
    assert_eq!(kind_of("pappB"), None, "{v:?}");
    // the declared type mentions `f i` under a disjunction on i: one type, its endpoints built
    // by substitution (a β-redex), not read back as `f 0` in one branch
    assert_eq!(kind_of("extB"), None, "{v:?}");
    assert_eq!(kind_of("useP"), None, "{v:?}");
    assert_eq!(kind_of("useG"), None, "{v:?}");
    assert_eq!(kind_of("letLam"), None, "{v:?}");
    // a pretype cannot be let-bound as a value: an error, not a panic in read-back
    assert_eq!(kind_of("letPre"), Some(EK::TypeMismatch), "{v:?}");
    // a type with a face dead in one branch of an enclosing disjunction is one type
    assert_eq!(kind_of("r1"), None, "{v:?}");
    assert_eq!(kind_of("nest"), None, "{v:?}");
    // a λ at a `[φ] →` goal binds the NEXT argument (the Bool), the proof being silent: `o` is
    // the Bool here, so `o o` is ill-typed
    assert!(kind_of("stale").is_some(), "{v:?}");
    assert_eq!(kind_of("fi"), None, "{v:?}");
}

/// The elaborator never builds a split that does not cover where it stands (it evaluates what it
/// builds, and the kernel's evaluator has no value for an uncovered split); a hole in a face that
/// can never hold is still reported; a type under a disjunction serves when one branch's reading
/// converts to every other's (whichever branch that is); a path type's endpoints may mention a
/// variable an enclosing face determines.
#[test]
fn no_uncovered_split_and_branch_independent_types() {
    let src = format!(
        "{PATH}
abbrev E1 : Type 0
E1 = (i : 𝕀) → Bool [ i = 0 ↦ [ ] | i = 1 ↦ true ]

abbrev subS : (i : 𝕀) → Bool [ i = 0 ↦ [ ] ] → Bool
subS i s = s

abbrev dh : (i : 𝕀) → [ i = 0 ] → Bool
dh i = [ i = 0 ↦ true | i = 1 ↦ ?forgotten ]

abbrev w2 : (b : Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool [ i = 1 ↦ b ] → Bool
w2 b i s = s

abbrev w3 : (b : Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool [ i = 0 ↦ b ] → Bool
w3 b i s = s

abbrev extOk : (f : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (j : 𝕀) → Bool [ j = 0 ↦ f i | j = 1 ↦ f i ]
extOk f i = λ j. f i

abbrev r8 : (A : Type 0) (a b : A) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → A [ i = 0 ↦ a | j = 0 ↦ b ] → A
r8 A a b i j s = s
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let cne = Some(EK::KernelRejected(
        antt_terms::ErrorKind::CofibrationNotEntailed,
    ));
    assert_eq!(kind_of("E1"), cne, "{v:?}");
    assert_eq!(kind_of("subS"), cne, "{v:?}");
    // (nothing is wrong with `dh`, and it is not finished either: a `?` stands in its text)
    let dh = decls.iter().find(|d| d.name == "dh").unwrap();
    assert_eq!(dh.status, Status::HasHoles, "{v:?}");
    assert!(dh.errors.is_empty(), "{v:?}");
    assert!(
        dh.goals[0].goal_text().starts_with("(unreachable"),
        "{:?}",
        dh.goals
    );
    assert_eq!(
        notes_on(&src, &decls, "dh"),
        [(
            "?forgotten".to_string(),
            dead_text_note("it reads `i = 0 ∧ i = 1`")
        )]
    );

    assert_eq!(kind_of("w2"), None, "{v:?}");
    assert_eq!(kind_of("w3"), None, "{v:?}");
    assert_eq!(kind_of("extOk"), None, "{v:?}");
    // genuinely ill-formed (a ≢ b on the overlap): refused at the second face, not "define by cases"
    assert_eq!(kind_of("r8"), Some(EK::BoundaryMismatch), "{v:?}");
}

/// A system checked against a partial type `[ψ] → A` must cover `ψ`. The elaborator checks that
/// itself because it may evaluate what it builds before the kernel has checked it (a typed λ
/// binder's annotation is compared with the expected domain), and the evaluator panics there.
#[test]
fn a_partial_system_must_cover_its_cofibration() {
    let src = format!(
        "pub {PATH}
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

abbrev pub R : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → Type 0
R f n = Vec ℕ n

abbrev pub «use» : {{n : ℕ}} → (R (λ i. [ i = 0 ↦ true ]) n → ℕ) → Vec ℕ n → ℕ
«use» f v = f v

abbrev pub short : (i j : 𝕀) → [ j = 0 ] → Bool
short i j = [ i = 0 ↦ true ]

abbrev pub half : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
half i = [ i = 0 ↦ true ]

abbrev pub none : (i : 𝕀) → [ i = 0 ] → Bool
none i = [ ]

abbrev pub both : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
both i = [ i = 0 ↦ true | i = 1 ↦ false ]

abbrev pub wider : (i j : 𝕀) → [ i = 0 ∧ j = 0 ] → Bool
wider i j = [ i = 0 ↦ true ]

abbrev pub inAnn : (i : 𝕀) → ℕ
inAnn = λ i. «use» (λ (x : R (λ j. [ i = 0 ↦ true ]) (suc zero)). zero) (vcons zero vnil)

abbrev pub inAnnOpen : (i : 𝕀) → ℕ
inAnnOpen = λ i. «use» (λ (x : R (λ j. [ i = 0 ↦ true ]) _). zero) (vcons zero vnil)

abbrev pub okAnn : (i : 𝕀) → ℕ
okAnn = λ i. «use» (λ (x : R (λ j. [ j = 0 ↦ true ]) (suc zero)). zero) (vcons zero vnil)

abbrev pub Q : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → Type 0
Q f n = ℕ

abbrev pub g : (f : (i : 𝕀) → [ i = 0 ] → Bool) → Q f zero → ℕ
g f q = q

abbrev pub mk : (f : (i : 𝕀) → [ i = 0 ] → Bool) → Q f zero
mk f = zero

abbrev pub inArg : (i : 𝕀) → ℕ
inArg = λ i. g (λ j. [ i = 0 ↦ true ]) (mk (λ j. [ j = 0 ↦ true ]))

abbrev pub under : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
under i j = [ j = 0 ↦ [ i = 0 ↦ true ] ]

abbrev pub underEmpty : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
underEmpty i j = [ j = 0 ↦ [ ] ]

abbrev pub underOk : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
underOk i j = [ j = 0 ↦ [ j = 0 ↦ true ] ]

abbrev pub byEnclosing : (i j : 𝕀) → [ i = 0 ] → ([ j = 0 ] → Bool)
byEnclosing i j = [ i = 0 ↦ [ i = 0 ↦ true ] ]

abbrev pub many : (i j : 𝕀) → [ i = 0 ∨ i = 1 ∨ j = 0 ] → Bool
many i j = [ i = 0 ↦ true ]

abbrev pub never : (i : 𝕀) → [ i = 0 ∧ i = 1 ] → [ ]
never i = [ ]

abbrev pub deadHyp : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → R (λ k. [ i = 1 ↦ true ]) zero
deadHyp i = vnil
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let kind_of = |n: &str| kind_of_in(&v, n);
    let cne = Some(EK::KernelRejected(
        antt_terms::ErrorKind::CofibrationNotEntailed,
    ));
    let message = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        d.errors[0].words().into_owned()
    };
    assert_eq!(kind_of("short"), cne, "{v:?}");
    assert_eq!(
        message("short"),
        "these faces do not cover `j = 0`, where the expected type `[j = 0] → …` needs this system defined: none of them holds on all of it; add a face for the rest of it"
    );
    // the branch of ψ that no face reaches is named
    assert_eq!(kind_of("half"), cne, "{v:?}");
    assert!(
        message("half").ends_with("none of them holds on all of `i = 1`; add a face for `i = 1`"),
        "{}",
        message("half")
    );
    assert_eq!(kind_of("none"), cne, "{v:?}");
    assert!(
        message("none").ends_with(
            "needs this system defined wherever `i = 0` holds; give it faces that cover `i = 0`"
        ),
        "{}",
        message("none")
    );
    assert_eq!(kind_of("both"), None, "{v:?}");
    // a face may reach further than ψ
    assert_eq!(kind_of("wider"), None, "{v:?}");
    // in an annotation the uncovered split is refused where it is written, not evaluated
    for n in ["inAnn", "inAnnOpen"] {
        assert_eq!(kind_of(n), cne, "{v:?}");
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let at = d.errors[0].span;
        assert_eq!(
            &src[at.start as usize..at.end as usize],
            "[ i = 0 ↦ true ]",
            "{n}"
        );
        assert!(
            message(n).starts_with("these faces do not cover `j = 0`"),
            "{}",
            message(n)
        );
    }
    assert_eq!(kind_of("okAnn"), None, "{v:?}");
    // and as a plain argument that a later argument's type mentions
    assert_eq!(kind_of("inArg"), cne, "{v:?}");
    // where ψ already holds it is not quoted (decided where the type was formed, it reads `⊤`)
    assert_eq!(kind_of("under"), cne, "{v:?}");
    assert_eq!(
        message("under"),
        "these faces do not cover the context here, where the cofibration of the expected partial type already holds, so this system must be defined everywhere here: none of them holds on all of it; add a face for the rest of it"
    );
    assert_eq!(kind_of("underEmpty"), cne, "{v:?}");
    assert!(
        message("underEmpty").starts_with("the empty system `[ ]` is defined nowhere, but here"),
        "{}",
        message("underEmpty")
    );
    assert_eq!(kind_of("underOk"), None, "{v:?}");
    // a face that holds only by an enclosing face covers; a ψ that cannot hold needs no face
    assert_eq!(kind_of("byEnclosing"), None, "{v:?}");
    assert_eq!(kind_of("never"), None, "{v:?}");
    // every branch of ψ that no face reaches is named
    assert_eq!(kind_of("many"), cne, "{v:?}");
    assert!(
        message("many").ends_with(
            "none of them holds on all of `i = 1`, nor on all of `j = 0`; add a face for each"
        ),
        "{}",
        message("many")
    );
    // a type under hypotheses that contradict each other is text in a dead position: nothing of it
    // is elaborated, so its system is asked to cover nothing. The body stands under them too.
    assert_eq!(kind_of("deadHyp"), None, "{v:?}");
    let noted = notes_on(&src, &decls, "deadHyp");
    let at: Vec<&str> = noted.iter().map(|(at, _)| at.as_str()).collect();
    assert_eq!(at, ["R (λ k. [ i = 1 ↦ true ]) zero", "vnil"], "{noted:?}");
}

/// The n-ary extension type (docs/kernel/extension-types.md §1–§2, §8; spec §4.3–§4.5): every
/// boundary shape elaborates to the kernel's `Ext` — a diagonal, one side, a conjunction, none
/// (`[ ]`, the boundary-less cube, the type of lines) — a λ binds all n dimensions
/// (`λ i. λ j.` too, and clause patterns), an application takes all n and carries the boundary
/// so a VARIABLE of the type computes to its face under the face's equation; a face mentioning an
/// ambient dimension or a cofibration variable, a λ with too few binders, a partial application
/// and a line where the cube is expected are located errors.
#[test]
fn nary_extension_types() {
    let src = format!(
        "{PATH}
abbrev Diag : (A : Type 0) (a : A) → Type 0
Diag A a = (i j : 𝕀) → A [ i = j ↦ a | i = 0 ↦ a ]

abbrev diagIn : (A : Type 0) (a : A) → Diag A a
diagIn A a = λ i j. a

abbrev diagIn2 : (A : Type 0) (a : A) → Diag A a
diagIn2 A a = λ i. λ j. a

abbrev diagIn3 : (A : Type 0) (a : A) → Diag A a
diagIn3 A a i j = a

abbrev onDiag : (A : Type 0) (a : A) (e : Diag A a) (k : 𝕀) → Path {{0}} A (e k k) a
onDiag A a e k = λ _. a

abbrev onEdgeLater : (A : Type 0) (a : A) (e : Diag A a) (k l : 𝕀) → [ k = 0 ] → Path {{0}} A (e k l) a
onEdgeLater A a e k l = λ _. a

abbrev eta : (A : Type 0) (a : A) (e : Diag A a) → Path {{0}} (Diag A a) (λ i j. e i j) e
eta A a e = λ _. e

abbrev Corner : (A : Type 0) (a b : A) (p : Path {{0}} A a b) → (i j : 𝕀) → A [ i = 0 ∧ j = 1 ↦ b ]
Corner A a b p = λ i j. p j

abbrev Free : (A : Type 0) → Type 0
Free A = (i : 𝕀) → A [ ]

abbrev toFree : (A : Type 0) → ((i : 𝕀) → A) → Free A
toFree A f = λ i. f i

abbrev fromFree : (A : Type 0) → Free A → (i : 𝕀) → A
fromFree A e = λ i. e i

abbrev applied : (A : Type 0) (a : A) (e : Diag A a) → A
applied A a e = e 0 1

abbrev Mixed : (A : Type 0) → Type 0
Mixed A = (x : A) (i j : 𝕀) → A [ i = 0 ↦ x ]

abbrev mixedIn : (A : Type 0) → Mixed A
mixedIn A = λ x (i j : 𝕀). x

abbrev typedBinders : (A : Type 0) (a : A) → Diag A a
typedBinders A a = λ (i : 𝕀) (j : 𝕀). a

abbrev ambient : (A : Type 0) (u : A) (k : 𝕀) → Type 0
ambient A u k = (i : 𝕀) → A [ k = 0 ↦ u ]

abbrev cofvar : (A : Type 0) (u : A) (φ : 𝔽) → Type 0
cofvar A u φ = (i : 𝕀) → A [ φ ↦ u ]

abbrev explicitSub : (A : Type 0) (u : A) (k : 𝕀) → (i : 𝕀) → (A [ k = 0 ↦ u ])
explicitSub A u k = λ i. u

abbrev tooFew : (A : Type 0) (f : (i j : 𝕀) → A) → (i j : 𝕀) → A [ ]
tooFew A f = λ i. f i

abbrev partial : (A : Type 0) (a : A) (e : Diag A a) (k : 𝕀) → (j : 𝕀) → A
partial A a e k = e k

abbrev lineNotCube : (A : Type 0) (f : (i : 𝕀) → A) → Free A
lineNotCube A f = f

abbrev useFree : {{B : Type 0}} → Free B → Bool
useFree e = true

abbrev lineNotCubeWhose : (A : Type 0) (f : (i : 𝕀) → A) → Bool
lineNotCubeWhose A f = useFree f

abbrev offDiag : (A : Type 0) (a : A) (p : Path {{0}} A a a) → Diag A a
offDiag A a p = λ i j. p i
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let msg = |n: &str| {
        decls
            .iter()
            .find(|d| d.name == n)
            .unwrap()
            .errors
            .first()
            .map(|e| e.message.finding())
            .unwrap_or_default()
    };
    for ok in [
        "Diag",
        "diagIn",
        "diagIn2",
        "diagIn3",
        "onDiag",
        "onEdgeLater",
        "eta",
        "Corner",
        "Free",
        "toFree",
        "fromFree",
        "applied",
        "explicitSub",
        "Mixed",
        "mixedIn",
        "typedBinders",
    ] {
        assert_eq!(status(ok), Status::Admitted, "{ok}: {} — {v:?}", msg(ok));
    }
    assert_eq!(
        kind_of("ambient"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExtBoundaryScope)),
        "{}",
        msg("ambient")
    );
    assert!(
        msg("ambient").contains("(i : 𝕀) → (A [ k = 0 ↦ u ])"),
        "{}",
        msg("ambient")
    );
    assert!(msg("cofvar").contains("[ φ ] → A"), "{}", msg("cofvar"));
    assert_eq!(
        kind_of("cofvar"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExtBoundaryScope))
    );
    assert_eq!(
        kind_of("tooFew"),
        Some(EK::ExpectedFunctionType),
        "{}",
        msg("tooFew")
    );
    assert!(
        msg("tooFew").contains("binds 1 of the 2 dimensions"),
        "{}",
        msg("tooFew")
    );
    assert_eq!(
        kind_of("partial"),
        Some(EK::ExpectedFunctionType),
        "{}",
        msg("partial")
    );
    assert!(
        msg("partial").contains("applied to 1 dimension(s)"),
        "{}",
        msg("partial")
    );
    assert_eq!(kind_of("lineNotCube"), Some(EK::TypeMismatch));
    assert!(
        msg("lineNotCube").contains("η-expand"),
        "{}",
        msg("lineNotCube")
    );
    // the closing clause follows the hint
    assert_eq!(kind_of("lineNotCubeWhose"), Some(EK::TypeMismatch));
    assert!(
        msg("lineNotCubeWhose").contains("η-expand it: `λ i. e i`; here `?0` is the implicit argument {B} of `useFree` (introduced at "),
        "{}",
        msg("lineNotCubeWhose")
    );
    // a boundary mismatch on the diagonal face is caught by the elaborator's own comparison of the
    // λ's faces (s4 §4.4 as built), ahead of the kernel's
    assert_eq!(kind_of("offDiag"), Some(EK::BoundaryMismatch));
    // the three λ spellings are one term; application at both dimensions η-expands a neutral
    assert_eq!(nf(&src, "diagIn"), nf(&src, "diagIn2"));
    assert_eq!(nf(&src, "diagIn"), nf(&src, "diagIn3"));
    assert_eq!(nf(&src, "diagIn"), "λ A a. λ i j. a");
    assert_eq!(
        with(&src, |c| c.ty("diagIn")).as_deref(),
        Some("(A : Type 0) → (a : A) → Diag A a")
    );
    assert_eq!(
        with(&src, |c| c.ty("toFree")).as_deref(),
        Some("(A : Type 0) → (𝕀 → A) → Free A")
    );
}

/// Higher-inductive declarations whose faces apply EARLIER PATH constructors at dimension terms
/// (the torus), a diagonal face over them (the 2-simplex), a one-sided square and a free
/// dimension with `[ ]` (docs/kernel/extension-types.md §7; spec §4.9) — admitted, their
/// constructors computing to their faces; a face applying a path constructor without its
/// dimension, and corners that disagree, rejected where they are declared.
#[test]
fn higher_constructors_with_path_faces_and_diagonals() {
    let src = format!(
        "{PATH}
data T² : Type 0 where
  pt   : T²
  p    : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q    : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

abbrev surfE : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]
surfE = λ i j. surf i j

abbrev face : (j : 𝕀) → Path {{0}} T² (surf 1 j) (q j)
face j = λ _. q j

abbrev diagonal : Path {{0}} T² pt pt
diagonal = λ k. surf k k

data Δ² : Type 0 where
  v0 v1 v2 : Δ²
  e01 : (i : 𝕀) → Δ² [ i = 0 ↦ v0 | i = 1 ↦ v1 ]
  e12 : (j : 𝕀) → Δ² [ j = 0 ↦ v1 | j = 1 ↦ v2 ]
  e02 : (k : 𝕀) → Δ² [ k = 0 ↦ v0 | k = 1 ↦ v2 ]
  tri : (i j : 𝕀) → Δ² [ j = 0 ↦ e01 i | i = 1 ↦ e12 j | i = j ↦ e02 i ]

abbrev triDiag : (k : 𝕀) → Path {{0}} Δ² (tri k k) (e02 k)
triDiag k = λ _. e02 k

data K : Type 0 where
  kpt : K
  sq  : (i j : 𝕀) → K [ i = 0 ↦ kpt | i = 1 ↦ kpt | j = 0 ↦ kpt ]

abbrev lid : Path {{0}} K kpt kpt
lid = λ i. sq i 1

data L : Type 0 where
  lpt : L
  ln  : (i : 𝕀) → L [ ]

abbrev lnCube : (i : 𝕀) → L [ ]
lnCube = λ i. ln i

data Cyl (A : Type 0) : Type 0 where
  inl inr : A → Cyl A
  seg : (a : A) (i : 𝕀) → Cyl A [ i = 0 ↦ inl a | i = 1 ↦ inr a ]
  csq : (a : A) (i j : 𝕀) → Cyl A [ i = 0 ↦ seg a j | i = 1 ↦ seg a j | j = 0 ↦ inl a | j = 1 ↦ inr a ]

abbrev cylFace : (A : Type 0) (a : A) (j : 𝕀) → Path {{0}} (Cyl A) (csq a 1 j) (seg a j)
cylFace A a j = λ _. seg a j

data BadArity : Type 0 where
  b0 : BadArity
  bp : (i : 𝕀) → BadArity [ i = 0 ↦ b0 | i = 1 ↦ b0 ]
  bs : (i j : 𝕀) → BadArity [ i = 0 ↦ bp | i = 1 ↦ bp j ]

data BadCorner : Type 0 where
  ka kb kc : BadCorner
  kseg : (i : 𝕀) → BadCorner [ i = 0 ↦ kb | i = 1 ↦ kc ]
  oops : (i j : 𝕀) → BadCorner [ i = j ↦ kb | j = 1 ↦ kseg i ]

data BadLine : Type 0 where
  l0 : BadLine
  ll : (i : 𝕀) → BadLine
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    for ok in [
        "T²", "surfE", "face", "diagonal", "Δ²", "triDiag", "K", "lid", "L", "lnCube", "Cyl",
        "cylFace",
    ] {
        assert_eq!(status(ok), Status::Admitted, "{ok}: {v:?}");
    }
    assert_eq!(kind_of("BadArity"), Some(EK::ConstructorArity));
    assert_eq!(
        kind_of("BadCorner"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::BoundaryMismatch))
    );
    assert_eq!(kind_of("BadLine"), Some(EK::NotASignature));
    assert_eq!(nf(&src, "diagonal"), "λ k. surf k k");
    assert_eq!(nf(&src, "lid"), "λ i. sq i 1");
}

/// A path constructor used bare or under-applied against an extension type η-expands
/// over the missing fields and dimensions (spec §4.5), and one of one dimension is refused at a line; a point constructor there is an error; an
/// operator whose type is an n-ary extension type takes dimensions written after the application.
#[test]
fn path_constructor_eta_and_operator_cubes() {
    let src = format!(
        "{PATH}
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev l : Path {{0}} S¹ base base
l = loop

abbrev ll : (i : 𝕀) → S¹
ll = loop

data Quot (A : Type 0) (R : A → A → Type 0) : Type 0 where
  cls : A → Quot A R
  eq : (a b : A) → R a b → (i : 𝕀) → Quot A R [ i = 0 ↦ cls a | i = 1 ↦ cls b ]

abbrev eqP : (A : Type 0) (R : A → A → Type 0) (a b : A) → R a b → Path {{0}} (Quot A R) (cls a) (cls b)
eqP A R a b = eq a b

data Sq : Type 0 where
  spt : Sq
  sq : (i j : 𝕀) → Sq [ i = 0 ↦ spt | j = 0 ↦ spt ]

abbrev whole : (i j : 𝕀) → Sq [ i = 0 ↦ spt | j = 0 ↦ spt ]
whole = sq

abbrev half : (i : 𝕀) → (j : 𝕀) → Sq [ j = 0 ↦ spt ]
half i = sq i

data C³ : Type 0 where
  c0 : C³
  cube : (i j k : 𝕀) → C³ [ ]

abbrev nestedCube : (i : 𝕀) → ((j k : 𝕀) → C³ [ ]) [ ]
nestedCube = cube

infix 5 ◌⊞◌
abbrev ◌⊞◌ : (i j k : 𝕀) → Bool [ ]
◌⊞◌ = λ i j k. true

abbrev at3 : (k l m : 𝕀) → Bool
at3 k l m = (k ⊞ l) m

abbrev sym : {{A : Type 0}} {{a b : A}} → Path {{0}} A a b → Path {{0}} A b a
sym {{a = a}} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]

abbrev symLoop : Path {{0}} S¹ base base
symLoop = sym loop

abbrev useQ : {{A : Type 0}} {{R : A → A → Type 0}} → Quot A R → Bool
useQ q = true

abbrev shortEq : (A : Type 0) (a b : A) → Bool
shortEq A a b = useQ (eq a b)

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data IZ : ℕ → Type 0 where
  ipt : (n : ℕ) → IZ n
  lki : {{n : ℕ}} → (i : 𝕀) → IZ (suc n) [ i = 0 ↦ ipt (suc n) | i = 1 ↦ ipt (suc n) ]

abbrev implEta : (n : ℕ) → Path {{0}} (IZ (suc n)) (ipt (suc n)) (ipt (suc n))
implEta n = lki

abbrev bad : Path {{0}} S¹ base base
bad = base

abbrev wrongEnd : Path {{0}} (Quot Bool (λ _ _. Bool)) (cls true) (cls true)
wrongEnd = eq true false true
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    for ok in ["l", "eqP", "whole", "half", "at3", "symLoop", "implEta"] {
        assert_eq!(status(ok), Status::Admitted, "{ok}: {v:?}");
    }
    assert_eq!(nf(&src, "l"), "λ i. loop i");
    assert_eq!(kind_of("ll"), Some(EK::TypeMismatch));
    assert_eq!(nf(&src, "whole"), "λ i j. sq i j");
    assert_eq!(kind_of("bad"), Some(EK::TypeMismatch));
    // an under-applied path constructor against its own data type: the hint, then what the
    // metavariable the two types show stands for (`{A}` is solved by then, `{R}` is not)
    assert_eq!(kind_of("shortEq"), Some(EK::TypeMismatch));
    let short = &decls.iter().find(|d| d.name == "shortEq").unwrap().errors[0];
    assert!(
        short.message.finding().contains(" is expected (apply it to all its fields and its dimension(s)); here `?0` is the implicit argument {R} of `useQ` (introduced at "),
        "{}",
        short.message.finding()
    );
    assert_eq!(short.related.len(), 1, "{:?}", short.related);
    assert_eq!(nf(&src, "implEta"), "λ n. λ i. lki {n = n} i");
    // a wrong endpoint on the η-built λ is the elaborator's own located boundary error
    assert_eq!(kind_of("wrongEnd"), Some(EK::BoundaryMismatch));
    assert!(
        decls.iter().find(|d| d.name == "wrongEnd").unwrap().errors[0]
            .message
            .finding()
            .contains("on the face"),
        "{:?}",
        decls.iter().find(|d| d.name == "wrongEnd").unwrap().errors
    );
}

/// A path type's faces are typed under their equation (`B i [ i = 0 ↦ b0 | … ]` is PathP itself;
/// an endpoint may apply a partial element live only there); a hole in a dead λ or clause body is
/// text in a dead position like any other, noted and not elaborated, and is still listed, as
/// unreachable; a face live in its own branch of an enclosing disjunction is not dead.
#[test]
fn dependent_paths_and_dead_code_reporting() {
    let src = format!(
        "{PATH}
abbrev Dep : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) → Type 0
Dep B b0 b1 = (i : 𝕀) → B i [ i = 0 ↦ b0 | i = 1 ↦ b1 ]

abbrev faceHyp : (u : (i : 𝕀) → [ i = 0 ] → Bool) (b : Bool) → Type 0
faceHyp u b = (i : 𝕀) → Bool [ i = 0 ↦ u i | i = 1 ↦ b ]

abbrev dc : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
dc i = ?h

abbrev dl : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
dl i = (λ (b : Bool). b) ?h2

abbrev join2 : (i : 𝕀) (a b : Bool) → [ i = 0 ∨ i = 1 ] → Bool
join2 i a b = [ i = 0 ↦ a | i = 1 ↦ b ]
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let get = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    assert_eq!(get("Dep").status, Status::Admitted, "{v:?}");
    assert_eq!(get("faceHyp").status, Status::Admitted, "{v:?}");
    for (n, hole) in [("dc", "?h"), ("dl", "?h2")] {
        let d = get(n);
        assert_eq!(d.status, Status::HasHoles, "{v:?}");
        assert!(d.errors.is_empty(), "{v:?}");
        assert!(d.goals.iter().all(|g| g.unreachable.is_some()), "{d:?}");
        assert_eq!(d.goals.len(), 1, "{d:?}");
        let noted = notes_on(&src, &decls, n);
        assert_eq!(noted.len(), 1, "{noted:?}");
        assert!(noted[0].0.ends_with(hole), "{noted:?}");
        assert!(
            noted[0].1.contains("(with `i = 0` assumed it reads `0 = 1`), so it is not checked or used: the empty system `[ ]` stands for it"),
            "{noted:?}"
        );
    }
    let j = get("join2");
    assert_eq!(j.status, Status::Admitted, "{v:?}");
    assert!(j.notes.is_empty(), "{:?}", j.notes);
}

/// V types (formation; `vin` against a V type with the equivalence read from the type; `vproj`),
/// `com` as the derived hcom-of-coe, and `∀ i. φ` eliminated to the clauses not mentioning `i` —
/// with the prelude's `Equiv` met structurally by a Σ-type of the same shape. ua's β-rule holds
/// by computation up to a `coe` along a constant line.
#[test]
fn v_types_com_and_forall() {
    let src = format!(
        "{PATH}
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path {{0}} B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Path {{0}} C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev VId : (A : Type 0) (e : Eqv A A) (i : 𝕀) → Type 0
VId A e i = V i A A e

abbrev uaβ : (A B : Type 0) (e : Eqv A B) (a : A) → B
uaβ A B e a = coe 0 1 (i. V i A B e) a

abbrev vinEx : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
vinEx A B e i a = vin i a (e.0 a)

abbrev vprojEx : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
vprojEx A B e i v = vproj i v e

abbrev comRefl : (A : Type 0) (a : A) → A
comRefl A a = com 0 1 (i. A) a [ ]

abbrev comLine : (B : 𝕀 → Type 0) (b : B 0) (p : (i : 𝕀) → B i) → B 1
comLine B b p = com 0 1 (i. B i) b [ 0 = 1 ↦ j. [ ] ]

abbrev c1 : Bool
c1 = com 0 1 (i. Bool) true [ ]

abbrev comDep : (B : 𝕀 → Type 0) (p : (i : 𝕀) → B i) (k : 𝕀) → B 1
comDep B p k = com 0 1 (i. B i) (p 0) [ k = 0 ↦ j. p j | k = 1 ↦ j. p j ]

abbrev comS : (k : 𝕀) (b : Bool) → Bool
comS k b = com 0 k (i. Bool) b [ 0 = 0 ↦ j. b ]

abbrev comP : (u : 𝕀 → Path {{0}} Bool true true) (k : 𝕀) → Path {{0}} Bool true true
comP u k = com 0 k (i. Path {{0}} Bool true true) (u 0) [ 0 = 0 ↦ j. u j ]

abbrev comSyn : Bool
comSyn = (com 0 1 (i. Bool × Bool) (true , false) [ ]).0

abbrev g3 : (j : 𝕀) → [ j = 0 ∨ j = 1 ] → [ ∀ i. (j = 1 ∨ i = 0) ] → Bool
g3 j = true

abbrev W : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) → 𝕀 → Type 0
W A B f c i = V i A B (f , c)

abbrev glW : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) (i : 𝕀) (a : A) → W A B f c i
glW A B f c i a = vin i a (f a)

abbrev unW : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) (i : 𝕀) → W A B f c i → B
unW A B f c i v = vproj i v (f , c)

abbrev c2 : Bool
c2 = com 0 1 (i. refl {{1}} (Type 0) Bool i) false [ ]

abbrev c3 : (k : 𝕀) → Bool
c3 k = com 0 1 (i. Bool) true [ k = 0 ↦ j. true | k = 1 ↦ j. true ]

abbrev allFace : (i : 𝕀) → [ ∀ j. (i = 0 ∨ j = 1) ] → Bool
allFace i = true

abbrev useAll : Bool
useAll = allFace 0
"
    );
    let (ok, v) = check(&src);
    assert!(ok, "{v:?}");
    assert_eq!(nf(&src, "uaβ"), "λ A B e a. coe 0 1 (z. B) (e.0 a)");
    // com computes at a data type: empty tubes give the carried cap, agreeing tubes likewise
    assert_eq!(
        (nf(&src, "c1"), nf(&src, "c2"), nf(&src, "c3")),
        ("true".into(), "false".into(), "λ (k : 𝕀). true".into())
    );
    assert_eq!(
        with(&src, |c| c.ty("allFace")).as_deref(),
        Some("(i : 𝕀) → [ i = 0 ] → Bool")
    );
    // ∀ under a disjunctive hypothesis is eliminated on the written formula, not per branch
    assert_eq!(
        with(&src, |c| c.ty("g3")).as_deref(),
        Some("(j : 𝕀) → [ j = 0 ∨ j = 1 ] → [ j = 1 ] → Bool")
    );
    assert_eq!(nf(&src, "comSyn"), "true");
}

/// An `hcom`'s type must be Kan, and a `vin`'s or `vproj`'s dimension its V type's own. The
/// elaborator requires both itself because it evaluates what it builds before the kernel has
/// checked it (a later comparison forces a `let`-bound composite), and the evaluator panics there.
#[test]
fn hcom_needs_a_kan_type_and_vin_vproj_their_types_dimension() {
    let src = format!(
        "{PATH}
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path {{0}} B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Path {{0}} C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev hcomSub : (A : Type 0) (a : A) (i : 𝕀) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
hcomSub A a i = let f : (x : A) → (A [ i = 0 ↦ a ]) = hcom 0 1 (λ x. a) [ ] in λ j. f a

abbrev hcomSubUnforced : (A : Type 0) (a : A) (i : 𝕀) → A
hcomSubUnforced A a i = let f : (x : A) → (A [ i = 0 ↦ a ]) = hcom 0 1 (λ x. a) [ ] in f a

abbrev hcomSubOpen : (A : Type 0) (a : A) (i : 𝕀) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
hcomSubOpen A a i = let f : (x : A) → (A [ i = 0 ↦ _ ]) = hcom 0 1 (λ x. a) [ ] in λ j. f a

abbrev idf {{ℓ}} : {{A : Type ℓ}} → A → A
idf x = x

abbrev hcomSubLate : (A : Type 0) (a : A) (i : 𝕀) (g : (x : A) → A [ i = 0 ↦ a ]) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
hcomSubLate A a i g = λ j. idf (hcom 0 1 g [ ]) a

abbrev hcomFn : (A : Type 0) (a : A) → A → A
hcomFn A a = hcom 0 1 (λ x. a) [ ]

abbrev vprojAt : (e : Eqv Bool Bool) (k : 𝕀) → Path {{0}} Bool true true
vprojAt e k =
  let y : (j : 𝕀) → V j Bool Bool e = λ j. vin j true (e.0 true) in
  let g : (j : 𝕀) → Bool = λ j. vproj k (y j) e in
  λ i. g 0

abbrev vinAt : (e : Eqv Bool Bool) (j : 𝕀) → Path {{0}} Bool true true
vinAt e j =
  let g : (k : 𝕀) → Bool = λ k. (let y : V j Bool Bool e = vin k true (e.0 true) in vproj j y e) in
  λ i. g 0

abbrev vBoth : (e : Eqv Bool Bool) (j : 𝕀) → Bool
vBoth e j = let y : V j Bool Bool e = vin j true (e.0 true) in vproj j y e
"
    );
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let kind_of = |n: &str| kind_of_in(&v, n);
    let message = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        d.errors[0].message.finding()
    };
    let not_kan = Some(EK::KernelRejected(antt_terms::ErrorKind::NotKan));
    // forced by the λ's comparison with the path type's faces, or not: refused at the `hcom`
    assert_eq!(kind_of("hcomSub"), not_kan, "{v:?}");
    assert_eq!(kind_of("hcomSubUnforced"), not_kan, "{v:?}");
    assert!(
        message("hcomSub").starts_with("`hcom` composes in a Kan type (one in some `Type ℓ`), but"),
        "{}",
        message("hcomSub")
    );
    // a pretype whatever its `_` becomes is refused by its shape, the `_` still open
    assert_eq!(kind_of("hcomSubOpen"), not_kan, "{v:?}");
    // a type not yet known at the `hcom` would be decided by its cap: a pretype never solves
    // `idf`'s `{A : Type ℓ}`, so the refusal is at the cap, before any `hcom` is made at one
    assert_eq!(kind_of("hcomSubLate"), Some(EK::TypeMismatch), "{v:?}");
    assert_eq!(kind_of("hcomFn"), None, "{v:?}");
    // the kinds are the kernel's own for the same mistakes; the refusal is at the dimension
    let at = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let s = d.errors[0].span;
        src[s.start as usize..s.end as usize].to_string()
    };
    assert_eq!(
        kind_of("vprojAt"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::TypeMismatch)),
        "{v:?}"
    );
    assert!(
        message("vprojAt").starts_with(
            "this `vproj` is written at the dimension `k`, but the element it projects from has type `V j …`"
        ),
        "{}",
        message("vprojAt")
    );
    assert_eq!(at("vprojAt"), "k");
    assert_eq!(
        kind_of("vinAt"),
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExpectedVType)),
        "{v:?}"
    );
    assert!(
        message("vinAt").starts_with(
            "this `vin` is written at the dimension `k`, but the type expected here is `V j …`"
        ),
        "{}",
        message("vinAt")
    );
    assert_eq!(at("vinAt"), "k");
    // (each advises the type's own dimension, not the one that was written)
    for n in ["vprojAt", "vinAt"] {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        assert_eq!(
            d.errors[0].advice().as_deref(),
            Some("write `j` here"),
            "{n}"
        );
    }
    assert_eq!(at("hcomSub"), "hcom 0 1 (λ x. a) [ ]");
    assert_eq!(kind_of("vBoth"), None, "{v:?}");
}

/// Indexed families and higher inductive types are declared through the kernel's theory of
/// signatures: an index telescope after the colon, constructor targets `X p̄ ē` with the index
/// terms checked against it (parameters uniform), recursive fields at their own instances; a
/// path constructor `c : (x̄ : Ā) → (i : 𝕀) → X p̄ ē [ i = 0 ↦ m₀ | i = 1 ↦ m₁ ]` with faces in
/// the closed boundary grammar (earlier point constructors applied, recursive fields), and a
/// path constructor applied in a term, its boundary checked by the kernel.
#[test]
fn indexed_families_and_hits_are_declared() {
    let src = format!(
        "{PATH}
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

data Fin : ℕ → Type 0 where
  fz : {{n : ℕ}} → Fin (suc n)
  fs : {{n : ℕ}} → Fin n → Fin (suc n)

abbrev v2 : Vec ℕ (suc (suc zero))
v2 = cons {{n = suc zero}} zero (cons {{n = zero}} (suc zero) nil)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev loopP : Path {{0}} S¹ base base
loopP = λ i. loop i

data Quot (A : Type 0) (R : A → A → Type 0) : Type 0 where
  cls : A → Quot A R
  eq  : (a b : A) → R a b → (i : 𝕀) → Quot A R [ i = 0 ↦ cls a | i = 1 ↦ cls b ]

abbrev eqP : (A : Type 0) (R : A → A → Type 0) (a b : A) → R a b → Path {{0}} (Quot A R) (cls a) (cls b)
eqP A R a b r = λ i. eq a b r i

data Trunc (A : Type 0) : Type 0 where
  inc    : A → Trunc A
  squash : (x y : Trunc A) → (i : 𝕀) → Trunc A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev badIdx : Vec ℕ zero
badIdx = cons {{n = zero}} zero nil

data Bad (A : Type 0) : Type 0 where
  mk : Bad ℕ

data Bad2 : ℕ → Type 0 where
  mk2 : Bad2 nil

data Bad3 : Type 0 where
  pt : Bad3
  ln : (i : 𝕀) → Bad3 [ i = 0 ↦ Bad3 | i = 1 ↦ pt ]

data Bad4 : Type 0 where
  b0 b1 : Bad4
  seg : (i : 𝕀) → Bad4 [ i = 0 ↦ b0 | i = 1 ↦ b0 ]

abbrev wrongEnd : Path {{0}} Bad4 b0 b1
wrongEnd = λ i. seg i

abbrev idf : (C : Type 0) → C → C
idf C c = c

data T1 : Type 1 where
  inj : (B : Type 0) → B → T1
  mk  : (x : T1) → (B : Type 0) → (b : B) → (i : 𝕀) → T1 [ i = 0 ↦ x | i = 1 ↦ inj B (idf B b) ]

data T2 (A : Type 0) : Type 0 where
  c2 : {{n : ℕ}} → Vec A n → T2 A
  p2 : (a : A) → (i : 𝕀) → T2 A [ i = 0 ↦ c2 {{n = zero}} nil | i = 1 ↦ c2 {{n = suc zero}} (cons {{n = zero}} a nil) ]

infixr 5 ◌∷◌
data Bag (A : Type 0) : Type 0 where
  bnil : Bag A
  ◌∷◌  : A → Bag A → Bag A
  comm : (x y : A) (xs : Bag A) (i : 𝕀) → Bag A [ i = 0 ↦ x ∷ y ∷ xs | i = 1 ↦ y ∷ x ∷ xs ]

data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A

data PM (A : Type 0) : Type 0 where
  inA : Maybe A → PM A
  pth : (a : A) → (i : 𝕀) → PM A [ i = 0 ↦ inA (just a) | i = 1 ↦ inA nothing ]

data TH (A : Type 0) : Type 0 where
  tinc : A → TH A
  tsq  : (x : TH A) (a : A) → (i : 𝕀) → TH A [ i = 0 ↦ x | i = 1 ↦ tinc {{! a !}} ]

abbrev synFin : ℕ
synFin = let k = fz {{n = zero}} in zero

abbrev unapplied : Path {{0}} S¹ base base
unapplied = loop

data TR (A : Type 0) : Type 0 where
  rinc : A → TR A
  rbad : (x : TR A) (g : TR A → A) → (i : 𝕀) → TR A [ i = 0 ↦ x | i = 1 ↦ rinc (g x) ]

abbrev synLoop : S¹
synLoop = let x = loop 0 in x
"
    );
    let v = with(&src, verdicts);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    for ok in [
        "Vec", "Fin", "v2", "S¹", "loopP", "Quot", "eqP", "Trunc", "Bad4", "T2",
    ] {
        assert_eq!(kind_of(ok), None, "{ok}: {v:?}");
    }
    // cons lands in Vec ℕ (suc zero), not Vec ℕ zero: the kernel compares the target's indices
    assert!(kind_of("badIdx").is_some(), "{v:?}");
    assert_eq!(kind_of("Bad"), Some(EK::NotASignature), "{v:?}");
    assert_eq!(kind_of("Bad2"), Some(EK::ConstructorOfWrongType), "{v:?}");
    assert_eq!(kind_of("Bad3"), Some(EK::NotASignature), "{v:?}");
    // seg's endpoints are b0 and b0: a path from b0 to b1 it is not (the elaborator compares the
    // λ's faces with the path type's, s4 §4.4 as built)
    assert_eq!(kind_of("wrongEnd"), Some(EK::BoundaryMismatch), "{v:?}");
}

/// §4.4 (ii): at a `[φ] → A` goal a λ binds A's first argument and the proof of φ is introduced
/// silently (also between two written binders and before a hole, whose goal is then `A` under
/// φ); at an application the proof is inserted by entailment, and nothing is written for it.
#[test]
fn the_proof_of_a_cofibration_is_never_written() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

abbrev k : (i : 𝕀) → [ i = 0 ] → Bool → Bool
k i = λ b. b

abbrev k2 : (i : 𝕀) → Bool → [ i = 0 ] → [ i = 1 ∨ i = 0 ] → Bool → Bool
k2 i = λ a b. a

abbrev use1 : (i : 𝕀) → [ i = 0 ] → Bool
use1 i = k i true

abbrev use2 : (i : 𝕀) → [ i = 0 ] → Bool
use2 i = k i _ false

abbrev hole : (i : 𝕀) → [ i = 0 ] → Bool
hole i = ?g

abbrev bad : (i : 𝕀) → [ i = 0 ] → Bool
bad i = k i true true

abbrev fi : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
fi i = λ x. x

abbrev fi2 : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
fi2 i = λ {A} x. x

abbrev named : (i : 𝕀) (o : [ i = 0 ]) → Bool
named i = true

abbrev app {ℓ} : {A : Type ℓ} → (A → Bool) → Bool
app f = true

abbrev annot : (i : 𝕀) → Bool
annot i = app {0} (λ (o : [ i = 0 ]). true)

abbrev k3 : (i : 𝕀) → [ i = 0 ] → Bool → Bool → Bool
k3 i = λ a b. a

abbrev swallow : (i : 𝕀) → [ i = 0 ] → Bool
swallow i = k3 i false _ true

abbrev use4 : (i : 𝕀) → [ i = 0 ] → Bool → Bool
use4 i = k3 i true _

abbrev use3 : (i : 𝕀) → [ i = 0 ] → Bool
use3 i = k3 i true _

abbrev g : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
g i x = x

abbrev useG2 : Bool → Bool
useG2 = g 0 {A = Bool} _
";
    let c = antt_terms::with_large_stack(move |_| {
        crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED)
    });
    let get = |n: &str| {
        c.decls
            .iter()
            .find(|d| d.name == n)
            .unwrap_or_else(|| panic!("{n}: {:?}", c.decls))
    };
    for ok in ["k", "k2", "use1", "fi", "fi2"] {
        assert_eq!(get(ok).status, Status::Admitted, "{ok}: {:?}", get(ok));
    }
    // naming the proof in a Π, or annotating a λ binder with `[φ]`, is refused with §4.4 (ii)'s
    // message; a `_` is an ordinary placeholder, so `k i _ false` and `k3 i false _ true` are over-applied
    for (bad, needle) in [
        ("named", "never named"),
        ("annot", "never binds the proof"),
        ("use2", ""),
        ("swallow", ""),
        ("use4", ""),
        ("useG2", ""),
    ] {
        let d = get(bad);
        assert_eq!(d.status, Status::Rejected, "{bad}: {d:?}");
        assert!(
            d.errors
                .iter()
                .any(|e| e.message.finding().contains(needle)),
            "{bad}: {d:?}"
        );
    }
    // `k3 i true _` at goal Bool: the `_` is the second Bool, left undetermined — not the proof
    assert_eq!(get("use3").status, Status::Unsolved, "{:?}", get("use3"));
    // the hole's goal is Bool, under i = 0 — not the partial type
    let h = get("hole");
    assert_eq!(h.status, Status::HasHoles, "{h:?}");
    assert_eq!(h.goals[0].goal_text(), "Bool", "{h:?}");
    // a second explicit argument where the function (after its silent proof) takes one: rejected
    assert_eq!(get("bad").status, Status::Rejected, "{:?}", get("bad"));
}

/// A sketch whose last clause is wrong whatever fills the holes: it has `zero` where its faces want `suc k`. A later argument's match stands inside the cube, so a face is ONE comparison of
/// two eliminators: it meets the holes first, waits, and is owed whole. So the sketch stands, with the case listed among what waits for a hole; and the finished text is refused. A listed loss.
/// In `x` antt has something to fill in, the `{A}` of `id`; in
/// `w` nothing.
#[test]
fn a_clause_of_a_sketch_that_misses_a_face_behind_a_hole_is_refused_once_the_holes_are_filled() {
    let src = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]

abbrev id : {A : Type 0} → A → A
id a = a

abbrev w : S¹ → C → ℕ → ℕ
w base (pt n) zero = zero
w base (pt n) (suc k) = suc k
w base (node c) k = w base c k
w base (seg n j) zero = zero
w base (seg n j) (suc k) = suc k
w (loop i) (pt n) zero = ?wz
w (loop i) (pt n) (suc k) = ?ws
w (loop i) (node c) k = w (loop i) c k
w (loop i) (seg n j) zero = zero
w (loop i) (seg n j) (suc k) = zero

abbrev x : S¹ → C → ℕ → ℕ
x base (pt n) zero = zero
x base (pt n) (suc k) = suc k
x base (node c) k = x base c k
x base (seg n j) zero = zero
x base (seg n j) (suc k) = suc k
x (loop i) (pt n) zero = ?xz
x (loop i) (pt n) (suc k) = ?xs
x (loop i) (node c) k = x (loop i) c k
x (loop i) (seg n j) zero = zero
x (loop i) (seg n j) (suc k) = id zero
";
    let checked = |text: String| {
        antt_terms::with_large_stack(move |_| {
            crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED)
        })
    };
    // the sketch stands, and the faulty case is listed among what waits for a hole
    let c = checked(src.to_string());
    for name in ["w", "x"] {
        let f = c.decls.iter().find(|d| d.name == name).expect("declared");
        assert_eq!(f.status, Status::HasHoles, "{:?}", f.errors);
        assert!(f.errors.is_empty(), "{:?}", f.errors);
        let owed = format!("{name} (loop i) (seg n j) zero = zero");
        assert!(
            (f.goals.iter()).any(|g| g.waiting.iter().any(|w| w.text == owed)),
            "{:?}",
            f.goals
        );
    }
    // the holes filled by what their own faces ask for: the clash is told
    let filled = (src.replace("?wz", "zero").replace("?xz", "zero"))
        .replace("?ws", "suc k")
        .replace("?xs", "suc k");
    let c = checked(filled);
    for name in ["w", "x"] {
        let f = c.decls.iter().find(|d| d.name == name).expect("declared");
        assert_eq!(f.status, Status::Rejected, "{:?}", f.goals);
        assert_eq!(
            f.errors[0].kind.name(),
            "BoundaryMismatch",
            "{:?}",
            f.errors
        );
        let clash = format!("on the face `j = 0` the case `{name} (loop i) (seg n j) k` gives `");
        assert!(
            f.errors[0].message.finding().contains(&clash),
            "{:?}",
            f.errors
        );
    }
}

/// A hole written as a path constructor's case's body is assumed, by the cases beneath that must
/// agree with it on shared faces, as a constant OF ITS BOUNDARY TYPE `Π Γ. A [φ ↦ u]`, read through
/// `out_s` (matches §16.6): so a later case that splits further — whose motive reads the
/// earlier cases back as faces that must agree where they overlap — is typed, its goals are
/// reported and the definition has holes rather than an error. `w`: two cubes; `v`: three (every
/// cube the body's own case opened is recorded, not only the last). `n`: the hole stands under
/// `suc`, not as the body, so it carries no boundary and the split beneath `seg` still names it.
#[test]
fn a_hole_as_a_path_case_body_carries_its_boundary_to_the_cases_beneath() {
    let src = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]

abbrev w : S¹ → C → ℕ → ℕ
w base (pt n) zero = zero
w base (pt n) (suc k) = suc k
w base (node c) k = w base c k
w base (seg n j) zero = zero
w base (seg n j) (suc k) = suc k
w (loop i) (pt n) zero = ?wz
w (loop i) (pt n) (suc k) = ?ws
w (loop i) (node c) k = w (loop i) c k
w (loop i) (seg n j) zero = {! zero !}
w (loop i) (seg n j) (suc k) = {! zero !}

abbrev v : S¹ → S¹ → C → ℕ
v base base (pt n) = n
v base base (node c) = v base base c
v base base (seg n j) = n
v base (loop i') (pt n) = ?
v base (loop i') (node c) = v base (loop i') c
v base (loop i') (seg n j) = ?
v (loop i) base (pt n) = ?
v (loop i) base (node c) = v (loop i) base c
v (loop i) base (seg n j) = ?
v (loop i) (loop i') (pt n) = ?
v (loop i) (loop i') (node c) = v (loop i) (loop i') c
v (loop i) (loop i') (seg n j) = ?

abbrev n : S¹ → C → ℕ
n base (pt m) = suc m
n base (node c) = n base c
n base (seg m j) = suc m
n (loop i) (pt m) = suc ?np
n (loop i) (node c) = n (loop i) c
n (loop i) (seg zero j) = ?
n (loop i) (seg (suc m) j) = ?
";
    let checked = |text: String| {
        antt_terms::with_large_stack(move |_| {
            crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED)
        })
    };
    let c = checked(src.to_string());
    let get = |x: &str| c.decls.iter().find(|d| d.name == x).expect("declared");
    let w = get("w");
    assert_eq!(w.status, Status::HasHoles, "{:?}", w.errors);
    assert_eq!(w.goals.len(), 4);
    // A probe there is asked of the case's faces. The match on `k` stands inside the cube, so a face is one comparison for both clauses of `seg`, and it meets a hole first: neither probe is
    // refused, the wrong one either (on its faces the last clause must be `suc k`), and neither is told that it fits: each is told what still waits. A listed loss.
    let pt = [
        "w (loop i) (pt n) zero = ?wz",
        "w (loop i) (pt n) (suc k) = ?ws",
    ];
    let seg = [
        "w (loop i) (seg n j) zero = {! zero !}",
        "w (loop i) (seg n j) (suc k) = {! zero !}",
    ];
    for (k, waits) in [
        (2, vec![pt[0], pt[1], seg[0], seg[1]]),
        (3, vec![pt[0], pt[1], seg[0]]),
    ] {
        let p = w.goals[k].probe.as_ref().expect("a probe");
        assert!(p.fits && p.error.is_none(), "{p:?}");
        let owed: Vec<&str> = p.owed.iter().map(|w| w.text.as_str()).collect();
        assert_eq!(owed, waits, "{k}");
        assert!(
            p.unchecked.as_deref().is_some_and(|said| said.starts_with(
                "with the contents in place not everything is checked yet: these wait for a hole outside them: `w (loop i) (pt n) zero = ?wz`, "
            )),
            "{p:?}"
        );
    }
    // With the other holes filled the wrong contents are refused, and the right ones fit, with nothing left to wait for.
    let with_the_rest_filled = |contents: &str| {
        let text = (src.replace("= ?wz", "= zero").replace("= ?ws", "= suc k"))
            .replace(seg[0], "w (loop i) (seg n j) zero = zero")
            .replace(
                seg[1],
                &format!("w (loop i) (seg n j) (suc k) = {{! {contents} !}}"),
            );
        let c = checked(text);
        let w = c.decls.iter().find(|d| d.name == "w").expect("declared");
        assert_eq!(w.goals.len(), 1, "{:?}", w.goals);
        w.goals[0].probe.clone().expect("a probe")
    };
    let wrong = with_the_rest_filled("zero");
    let said = wrong.error.as_deref().unwrap_or_default();
    assert!(
        said.contains("on the face `j = 0` the case `w (loop i) (seg n j) k` gives `"),
        "{wrong:?}"
    );
    let right = with_the_rest_filled("suc k");
    assert!(
        right.fits && right.owed.is_empty() && right.unchecked.is_none(),
        "{right:?}"
    );
    let v = get("v");
    assert_eq!(v.status, Status::HasHoles, "{:?}", v.errors);
    assert_eq!(v.goals.len(), 6);
    // a hole UNDER `suc`, not as the body: the case stands for the later ones as an opaque
    // constant of its method type, read back as `suc ?np` where a later case or probe meets it
    // — so the split beneath `seg` is typed and all three goals
    // are reported
    let n = get("n");
    assert_eq!(n.status, Status::HasHoles, "{:?}", n.errors);
    assert_eq!(n.goals.len(), 3);
    assert!(
        n.goals.iter().all(|gl| gl.probe_error().is_none()),
        "{:?}",
        n.goals
    );
}

/// What an unfinished case's constant is abstracted over is bound by each entry's SORT, and the
/// constant leaves with its split however the split is left (matches §16.6 "An unfinished case stands by
/// its type"; guards against internal errors and, in `m2`, a false mismatch): `f`'s `base` cases
/// hold their holes inside an argument and use the module's COFIBRATION parameter `φ` as a
/// cofibration, so for the cases beneath `loop` they stand opaque over `φ` among other entries —
/// bound by a cofibration binder, otherwise the goals beneath, reading the case back, decide
/// `[φ ↦ …]` at a term variable; `h`'s `seg` case is a SMALL term over `seg n i`'s dimension with a system
/// on it, read back under its interval binder by the goal beneath `loop j` (the report fixture
/// `HoleBeneathSecondCube` met the dimension only through a case too large to be read back
/// since); `m1`'s and `m2`'s probes hold an `elim` whose holed `base` case stands opaque and
/// whose `loop` case then fails — the probe records that and the declaration goes on, the failed
/// split's constant gone with it: `m1`'s later clause uses the dimension bound where that
/// constant stood, `m2`'s second `elim` compares `suc zero` with its own `base` case `suc ?`,
/// which reaches the hole and waits (no mismatch against the OTHER `elim`'s stale case).
#[test]
fn an_unfinished_case_is_abstracted_by_sort_and_scoped_to_its_split() {
    let src = r"
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data C : Type 0 where
  pt : ℕ → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
data Bool : Type 0 where
  true false : Bool
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev k : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ
k φ u = zero

mod _ (φ : 𝔽) where
  abbrev f : S¹ → C → ℕ
  f base (pt n) = k φ ([ φ ↦ {! !} ])
  f base (seg n j) = k φ ([ φ ↦ {! !} ])
  f (loop i) (pt n) = {! !}
  f (loop i) (seg n j) = {! !}

abbrev h : S¹ → C → S¹ → ℕ
h base (pt n) base = suc n
h base (pt n) (loop j) = suc n
h base (seg n i) base = hcom 0 1 (suc {! !}) [ i = 0 ↦ _. suc n | i = 1 ↦ _. suc n ]
h base (seg n i) (loop j) = {! suc n !}
h (loop l) d y = {! !}

abbrev add : ℕ → ℕ → ℕ
add zero b = b
add (suc a) b = suc (add a b)
abbrev cnt : S¹ → ℕ
cnt base = zero
cnt (loop i) = zero

abbrev m1 : S¹ → S¹ → ℕ
m1 base y = {! elim y [ base ↦ suc {! !} | loop i ↦ true ] !}
m1 (loop i) y = cnt (loop i)

abbrev m2 : S¹ → S¹ → ℕ
m2 x y = add {! elim y [ base ↦ suc (suc {! !}) | loop i ↦ true ] !} (elim x [ base ↦ suc {! !} | loop i ↦ suc zero ])
";
    let c = antt_terms::with_large_stack(move |_| {
        crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED)
    });
    let get = |x: &str| c.decls.iter().find(|d| d.name == x).expect("declared");
    for (name, goals) in [("f", 4), ("h", 3), ("m1", 2), ("m2", 3)] {
        let d = get(name);
        assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        assert_eq!(d.goals.len(), goals, "{name}: {:?}", d.goals);
    }
    // (`h`'s probe `{! suc n !}` beneath the dimension-abstracted case: not refused)
    assert!(
        get("h").goals.iter().all(|gl| gl.probe_error().is_none()),
        "{:?}",
        get("h").goals
    );
}

/// A constructor of one data type with parameters, where no type is expected, states its own
/// type (s4 §4.5) — a bare one with an IMPLICIT field too (the field a metavariable,
/// as at any application); one applied to SOME of its fields, or bare with an implicit field
/// AFTER an explicit one, is a function head: its η-expansion ascribed with its
/// stated Π, to which the written arguments are applied as to a function; refused, in its own
/// words and before any metavariable is made (no stray obligation beside the error): too many
/// arguments, level arguments written on a constructor. (A path constructor of two dimensions or
/// more that is short of its fields or dimensions: `tests/simp_iff.rs`.)
#[test]
fn a_constructor_that_cannot_state_its_type_says_why() {
    let pre = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\ndata Susp (A : Type 0) : Type 0 where\n  north south : Susp A\n  merid : A → (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]\ndata Opt (A : Type 0) : Type 0 where\n  none : Opt A\n  some : A → Opt A\ndata W (A : Type 0) : ℕ → Type 0 where\n  mk : (x : A) → {n : ℕ} → Vec A n → W A n\n";
    // a bare constructor with an implicit field: the field a metavariable, the rest its Π
    let c = check_file(
        &format!(
            "{pre}abbrev vlen : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nvlen vnil = zero\nvlen (vcons x xs) = suc (vlen xs)\nabbrev r : ℕ\nr = let f = vcons in vlen (f zero vnil)\n"
        ),
        antt_terms::StackBudget::UNLIMITED,
    );
    assert!(
        c.accepted(),
        "{:?}",
        c.decls
            .iter()
            .map(|d| (&d.name, &d.errors, &d.obligations))
            .collect::<Vec<_>>()
    );
    // applied to some of its fields, the implicit one omitted or named; with an implicit field
    // AFTER an explicit one, applied up to it (the skeleton inserts it) or bare (a plain Π, every
    // binder then written at the `let`-bound value, which has no skeleton): a function head,
    // elaborating as a function of that signature would
    let funs = "abbrev vlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nvlen vnil = zero\nvlen (vcons x xs) = suc (vlen xs)\nabbrev wlen : {A : Type 0} {n : ℕ} → W A n → ℕ\nwlen (mk _ v) = vlen v\n";
    for src in [
        "r = let p = vcons zero in vlen (p vnil)\n",
        "r = let p = vcons {n = zero} zero in vlen (p vnil)\n",
        "r = let f = mk zero in wlen (f (vcons zero vnil))\n",
        "r = let f = mk in wlen (f zero (suc zero) (vcons zero vnil))\n",
    ] {
        assert_eq!(
            nf(&format!("{pre}{funs}abbrev r : ℕ\n{src}"), "r"),
            "suc zero",
            "{src}"
        );
    }
    // a path constructor of one dimension short of it: the function of its fields into the path that it is
    assert_eq!(
        nf(
            &format!("{pre}abbrev r : ℕ\nr = let l = merid zero in zero\n"),
            "r"
        ),
        "zero"
    );
    for (src, want) in [
        (
            "r = let p = some zero zero in zero\n",
            "too many arguments for constructor `some`",
        ),
        (
            "r = let p = vcons {0} zero in zero\n",
            "a constructor takes no level arguments",
        ),
    ] {
        let c = check_file(
            &format!("{pre}abbrev r : ℕ\n{src}"),
            antt_terms::StackBudget::UNLIMITED,
        );
        let r = c.decls.iter().find(|d| d.name == "r").expect("r");
        assert_eq!(r.status, Status::Rejected, "{src}: {:?}", r.errors);
        assert!(
            r.errors.iter().any(|e| e.message.finding().contains(want)) && r.obligations.is_empty(),
            "{src}: {:?} / {:?}",
            r.errors,
            r.obligations
        );
    }
}

/// A goal's type is shown in NORMAL form too when that differs from the glued form (spec §7.2
/// `Shown.normal`): computed after the declaration in a task of its own over the
/// hole's context; not in a cubical context (said, when the type could reduce), not when the
/// type is its own normal form (nothing added).
#[test]
fn a_goal_is_also_shown_in_normal_form() {
    let pre = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nabbrev two : ℕ\ntwo = suc (suc zero)\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n";
    let c = check_file(
        &format!(
            "{pre}abbrev f : (n : ℕ) → Vec ℕ (two + n)\nf n = let m = two + n in ?\nabbrev g : (n : ℕ) → Vec ℕ n\ng n = ?\nabbrev p : (x : ℕ) → (i : 𝕀) → Vec ℕ (two + x)\np x i = ?\nabbrev pn : (i : 𝕀) → ℕ\npn i = ?\nabbrev idV : (k : ℕ) → Vec ℕ k → Vec ℕ k\nidV k xs = xs\nabbrev h : (n : ℕ) → Vec ℕ (two + n)\nh n = let v = two + n in idV v ?\n"
        ),
        antt_terms::StackBudget::UNLIMITED,
    );
    let goal = |d: &str| {
        let r = c
            .decls
            .iter()
            .find(|r| r.name == d)
            .unwrap_or_else(|| panic!("{d}"));
        assert_eq!(r.goals.len(), 1, "{d}: {:?}", r.errors);
        r.goals[0].clone()
    };
    let f = goal("f");
    let s = f.goal.as_ref().expect("a type");
    assert_eq!(s.glued, "Vec ℕ m");
    assert_eq!(s.normal.as_deref(), Some("Vec ℕ (suc (suc n))"));
    assert_eq!(f.normal_note, None);
    // through an application's instantiation, with a `let` in the context
    let h = goal("h");
    let s = h.goal.as_ref().expect("a type");
    assert_eq!(
        s.normal.as_deref(),
        Some("Vec ℕ (suc (suc n))"),
        "{s:?} {:?}",
        h.normal_note
    );
    // already normal: nothing added
    let g = goal("g");
    assert_eq!(g.goal.as_ref().unwrap().normal, None);
    assert_eq!(g.normal_note, None);
    // under a dimension binder too — unless the type is plainly its own normal form (`ℕ`), when
    // there is nothing to say
    let p = goal("p");
    assert_eq!(
        p.goal.as_ref().unwrap().normal.as_deref(),
        Some("Vec ℕ (suc (suc x))"),
        "{:?}",
        p.normal_note
    );
    assert_eq!(p.normal_note, None);
    let pn = goal("pn");
    assert_eq!((pn.goal.unwrap().normal, pn.normal_note), (None, None));
    // a member of a `mutual` block (its task does not go through `run_recording`) too —
    // and its hole under a disjunction is still ONE goal (the branch merge runs after)
    let c = check_file(
        &format!(
            "{pre}mutual\n  data E : Type 0 where\n    ezero : E\n    esuc : O → E\n  data O : Type 0 where\n    osuc : E → O\nabbrev mutual\n  mE : E → Vec ℕ (two + zero)\n  mE ezero = ?\n  mE (esuc o) = vcons zero (vcons (mP o 0) vnil)\n  mP : O → (i : 𝕀) → ℕ [ ]\n  mP (osuc e) = λ i. hcom 0 1 zero [ (i = 0) ∨ (i = 1) ↦ j. ? ]\n"
        ),
        antt_terms::StackBudget::UNLIMITED,
    );
    let r = c.decls.iter().find(|r| r.name == "mE").expect("mE");
    assert_eq!(r.goals.len(), 1, "{:?}", r.errors);
    assert_eq!(
        r.goals[0].goal.as_ref().and_then(|s| s.normal.as_deref()),
        Some("Vec ℕ 2")
    );
    let r = c.decls.iter().find(|r| r.name == "mP").expect("mP");
    assert_eq!(r.goals.len(), 1, "{:?} {:?}", r.errors, r.goals);
}

/// A binder named like a MODULE, the first segment of published items' names, as `Prim` is of `Prim.Id`, keeps its name in a goal's
/// context. It hides the module there, so the module's item beside it is shown behind `package.`: what the context
/// shows is read back at the hole.
#[test]
fn a_binder_named_like_a_module_keeps_its_name() {
    let f = |body: &str| {
        let src =
            format!("{NAT}\nabbrev f : Prim.Id ℕ zero zero → (Prim : ℕ) → ℕ\nf p Prim = {body}\n");
        with(&src, |c| {
            c.decls.iter().find(|d| d.name == "f").unwrap().clone()
        })
    };
    let holed = f("?");
    assert_eq!(holed.status, Status::HasHoles, "{holed:?}");
    let cx = holed.goals[0].context_text();
    assert_eq!(cx, "p : package.Prim.Id ℕ 0 0\nPrim : ℕ");
    let pasted = f("let c : package.Prim.Id ℕ 0 0 = p in let d : ℕ = Prim in d");
    assert_eq!(pasted.status, Status::Admitted, "{:?}", pasted.errors);
}

/// An omitted implicit that only a LATER argument of the same application decides: the check of an earlier
/// argument's part that needs it waits, and is let through (spec §4.5 "A check waits for its type"). It is refused where it
/// stands, in the words of its own rule, when no later parameter mentions the implicit (in `after-a-proof` too, whose λ and later
/// argument follow a proof binder), and when the implicit is a nested application's (of another name or of the same one).
#[test]
fn a_check_waits_for_the_later_argument_that_decides_its_type() {
    let src = format!(
        "{NAT}
data Two (A : Type 0) (x y : A) : Type 0 where
  two : Two A x y

abbrev ap' : {{A B : Type 0}} (f : A → B) {{x y : A}} → Two A x y → ℕ
ap' f w = zero

abbrev first : {{A B : Type 0}} → (A → B) → ℕ → ℕ
first f n = n

abbrev later : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
later p q e = ap' (λ r. suc r.0) e

abbrev control : ℕ → ℕ
control n = first (λ r. suc r.0) n

abbrev nested : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
nested p q e = ap' (λ (s : ℕ × ℕ). first (λ r. suc r.0) zero) e

abbrev same-name : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
same-name p q e = ap' (λ (s : ℕ × ℕ). ap' (λ r. suc r.0)) e

abbrev through-another : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
through-another p q e = ap' (λ r. first (λ (n : ℕ). suc r.0) zero) e

abbrev third : {{A B : Type 0}} (n : ℕ) (f : A → B) (x : A) → ℕ
third n f x = n

abbrev not-first : ℕ × ℕ → ℕ
not-first p = third zero (λ r. suc r.0) p

abbrev pf : {{A : Type 0}} (i : 𝕀) → [ i = 0 ] → (g : A → ℕ) → ℕ → ℕ
pf i g n = n

abbrev after-a-proof : ℕ
after-a-proof = pf 0 (λ r. suc r.0) zero

abbrev fold' : {{A B : Type 0}} (f : A → B → B) (z : B) (p : A × A) → B
fold' f z p = z

abbrev not-written : (ℕ × ℕ) × (ℕ × ℕ) → ℕ
not-written = fold' (λ a acc. suc a.0) zero

infixl 20 ◌<$>◌
abbrev ◌<$>◌ : {{A B : Type 0}} → (A → B) → A → B
f <$> a = f a

abbrev operator : ℕ × ℕ → ℕ
operator p = (λ r. suc r.0) <$> p

mod _ (T : Type 0) where
  abbrev apm : {{A B : Type 0}} (f : A → B) {{x y : A}} → Two A x y → T → ℕ
  apm f w t = zero

  abbrev inside : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → T → ℕ
  inside p q e t = apm (λ r. suc r.0) e t
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let msg = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        d.errors[0].message.finding()
    };
    // let through: in a `mod _` block; the argument that waits is not the first; an operator application; the term that
    // waits stands inside another application's argument, and the outer one's later argument decides; no argument was written
    // for the parameter that mentions the implicit, and the expected type decides
    for n in [
        "later",
        "inside",
        "not-first",
        "operator",
        "through-another",
        "not-written",
    ] {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    // refused: a later parameter that does not mention it (in `after-a-proof`, after a proof binder); a nested application's
    // implicit
    for (n, head) in [
        ("control", "first"),
        ("nested", "first"),
        ("same-name", "ap'"),
        ("after-a-proof", "pf"),
    ] {
        assert!(
            msg(n).contains(&format!("the implicit argument {{A}} of `{head}`")),
            "{}",
            msg(n)
        );
    }
}

/// A check waits also if its first try has made metavariables, as long as all that the try did is confined to them (spec §4.5,
/// conditions (2) and (3)). Each `elim` here is refused for its motive, `{B}` of `ap''`, which the argument after it decides,
/// once its scrutinee has been read.
/// - `solved`: the scrutinee makes an implicit and solves it. `level`: a level metavariable too.
/// - `handed-over`: inside the scrutinee a tuple waits and is let through. Its stand-in goes with the try.
/// - `left-waiting`: inside the scrutinee a tuple waits that nothing lets through. It goes with the first try. It is refused
///   where it stands, in its own words, when the second try has left it again.
/// - `older`: the scrutinee decides `{C}`, which is older than the `elim`.
/// - `never`: nothing decides `{B}`: the `elim` is refused where it stands, in its own words.
/// - `nest`: the scrutinee holds an `elim` that has itself waited after it had made something.
/// - `a-nest-beside-one-that-waits`: the first argument waits after it has made something, and the second holds such a nest. (Guards against an internal error when ranges of dropped metavariables had to lie apart.)
#[test]
fn a_try_that_has_made_something_waits_if_that_is_all_it_did() {
    let src = format!(
        "{NAT}
abbrev wrap : {{X : Type 0}} → X → X
wrap x = x

abbrev wrapℓ {{ℓ}} : {{X : Type ℓ}} → X → X
wrapℓ x = x

abbrev pick : {{A : Type 0}} → A → A → ℕ → ℕ
pick a b n = n

abbrev lone : {{A : Type 0}} → A → ℕ → ℕ
lone a n = n

abbrev ap'' : {{A B : Type 0}} (f : A → B) → B → ℕ
ap'' f b = zero

abbrev k3 : {{B C : Type 0}} → ((C → C) → B) → B → C → ℕ
k3 f b c = zero

abbrev solved : ℕ
solved = ap'' (λ (r : ℕ). elim (wrap r) [ zero ↦ zero | suc n ↦ n ]) zero

abbrev level : ℕ
level = ap'' (λ (r : ℕ). elim (wrapℓ r) [ zero ↦ zero | suc n ↦ n ]) zero

abbrev handed-over : ℕ × ℕ → ℕ
handed-over p = ap'' (λ (r : ℕ). elim (pick (r, r) p r) [ zero ↦ zero | suc n ↦ n ]) zero

abbrev left-waiting : ℕ
left-waiting = ap'' (λ (r : ℕ). elim (lone (r, r) r) [ zero ↦ zero | suc n ↦ n ]) zero

abbrev older : ℕ
older = k3 (λ g. elim (g zero) [ zero ↦ zero | suc n ↦ n ]) zero zero

abbrev never : ℕ
never = ap'' (λ (r : ℕ). elim (wrap r) [ zero ↦ zero | suc n ↦ n ]) _

abbrev nest : ℕ
nest = ap'' (λ (r : ℕ). elim (ap'' (λ (s : ℕ). elim (wrap s) [ zero ↦ zero | suc n ↦ n ]) zero) [ zero ↦ zero | suc n ↦ n ]) zero

data Two2 (A B : Type 0) : Type 0 where
  two2 : Two2 A B

abbrev f5 : {{M N K : Type 0}} → Two2 M N → ((K → ℕ) → Two2 M N) → N → M → K → ℕ
f5 c o n m k = zero

abbrev a-nest-beside-one-that-waits : ℕ
a-nest-beside-one-that-waits = f5 (elim (wrap zero) [ zero ↦ two2 | suc n ↦ two2 ]) (λ h. elim (h (elim (wrap zero) [ zero ↦ zero | suc n ↦ n ])) [ zero ↦ two2 | suc n ↦ two2 ]) zero zero zero
"
    );
    let decls = with(&src, |c| c.decls.clone());
    for n in [
        "solved",
        "level",
        "handed-over",
        "older",
        "nest",
        "a-nest-beside-one-that-waits",
    ] {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        // (what a dropped try left open is not counted)
        assert_eq!(d.counters.metas_created, d.counters.metas_solved, "{d:?}");
    }
    let d = decls.iter().find(|d| d.name == "left-waiting").unwrap();
    assert_eq!(d.status, Status::Rejected, "{d:?}");
    assert_eq!(d.errors[0].kind, EK::ExpectedRecord, "{d:?}");
    let found = d.errors[0].message.finding();
    assert!(found.contains("{A} of `lone`"), "{found}");
    // (nothing is expected of the `elim` but `{B}`'s metavariable, the same in every case; at the outermost call's end `zero`, checked against it,
    // decides it, as in `ap'' (λ r. zero) _`. What is left open is the `_`, at ℕ.)
    let d = decls.iter().find(|d| d.name == "never").unwrap();
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert!(d.errors.is_empty(), "{d:?}");
    let [open] = &d.obligations[..] else {
        panic!("{d:?}")
    };
    assert_eq!(open.ty.glued, "ℕ", "{d:?}");
}

/// Each try of a check that waits makes level metavariables of its own, however many. Here the `elim` waits for four later arguments in turn, and its
/// scrutinee leaves 1,000 level arguments out, so five tries make 5,000. (With the implicit arguments written there is
/// one try.)
#[test]
fn each_try_of_a_check_that_waits_may_make_its_own_level_metavariables() {
    let nest = format!("{}r{}", "wrapℓ (".repeat(1000), ")".repeat(1000));
    let src = format!(
        "{NAT}
abbrev wrapℓ {{ℓ}} : {{X : Type ℓ}} → X → X
wrapℓ x = x

data Pr (a b c d : ℕ) : Type 0 where
  mkp : Pr a b c d

data Sg : ℕ → Type 0 where
  sg : (n : ℕ) → Sg n

abbrev sink : {{a b c d : ℕ}} (f : ℕ → Pr a b c d) → Sg d → Sg c → Sg b → Sg a → ℕ
sink f w x y z = zero

abbrev written : ℕ
written = sink {{a = zero}} {{b = zero}} {{c = zero}} {{d = zero}} (λ (r : ℕ). elim ({nest}) [ zero ↦ mkp | suc n ↦ mkp ]) (sg zero) (sg zero) (sg zero) (sg zero)

abbrev left-out : ℕ
left-out = sink (λ (r : ℕ). elim ({nest}) [ zero ↦ mkp | suc n ↦ mkp ]) (sg zero) (sg zero) (sg zero) (sg zero)
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let of = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    assert_eq!(
        of("written").status,
        Status::Admitted,
        "{:?}",
        of("written")
    );
    let d = of("left-out");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A numeral refused at a type not yet determined names a variable to write a type for only if that
/// cures it: the variable's type is the numeral's own, a metavariable applied to distinct variables.
#[test]
fn a_numerals_refusal_names_a_variable_only_of_the_numerals_own_type() {
    let src = format!(
        "{NAT}
abbrev two : {{Res : Type 0}} → (Res → (Res → Type 0) → Type 0) → ℕ
two f = zero

abbrev other : {{Res Oth : Type 0}} → (Oth → (Res → Type 0) → Type 0) → ℕ
other f = zero

abbrev step : {{A : ℕ → Type 0}} → ((n : ℕ) → A (suc n) → (A n → Type 0) → Type 0) → ℕ
step f = zero

abbrev at-suc : (A : ℕ → Type 0) → ((n : ℕ) → A (suc n) → (A (suc n) → Type 0) → Type 0) → ℕ
at-suc A f = zero

abbrev its-own-type : ℕ
its-own-type = two (λ r k. k 0)

abbrev under-variables : ℕ → ℕ → ℕ
under-variables a b = two (λ r k. k 0)

abbrev cured-at-the-binder : ℕ
cured-at-the-binder = two (λ (r : ℕ) k. k 0)

abbrev cured-by-a-let : ℕ
cured-by-a-let = two (λ r k. let r : ℕ = r in k 0)

abbrev shadowed : ℕ
shadowed = two (λ r k. let r : ℕ = zero in k 0)

abbrev another-metavariable : ℕ
another-metavariable = other (λ o k. k 0)

abbrev the-same-one-at-another-argument : ℕ
the-same-one-at-another-argument = step (λ n x k. k 0)

abbrev at-no-variable : ℕ
at-no-variable = at-suc _ (λ n x k. k 0)

abbrev a-hole : ℕ
a-hole = two {{Res = ?}} (λ (r : ℕ) k. k 0)
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let find = |n: &str| decls.iter().find(|d| d.name == n).expect(n);
    let said = |n: &str| {
        assert_eq!(find(n).status, Status::Rejected, "{n}");
        find(n).errors[0].words().into_owned()
    };
    assert!(
        said("its-own-type").ends_with(
            "; give it as `two {Res = …}`, or write a type for `r`, whose type is this same undetermined one (`λ (r : …). …` where a λ binds it, or `let r : … = r in …`), or put the numeral under a typed `let`"
        ),
        "{}",
        said("its-own-type")
    );
    assert!(
        said("under-variables").contains("write a type for `r`"),
        "{}",
        said("under-variables")
    );
    for n in ["cured-at-the-binder", "cured-by-a-let"] {
        assert_eq!(find(n).status, Status::Admitted, "{n}");
    }
    for n in [
        "shadowed",
        "another-metavariable",
        "the-same-one-at-another-argument",
        "at-no-variable",
        "a-hole",
    ] {
        assert!(!said(n).contains("write a type for"), "{n}: {}", said(n));
    }
}

/// A variable whose type is still an unsolved implicit, used where a dimension, a cofibration, a
/// V type's element or a data type's element is needed: each refusal says whose implicit the
/// unknown type is and how to give it, not a bare `?0 …`.
#[test]
fn a_variable_of_undetermined_type_is_refused_with_whose_implicit_it_is() {
    let src = format!(
        "{NAT}
abbrev app : {{A B : Type 0}} → (A → B) → A → B
app f a = f a

abbrev app1 : {{A : Type 0}} {{B : Type 1}} → (A → B) → A → B
app1 f a = f a

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev rfl : Path ℕ zero zero
rfl = λ _. zero

abbrev as-dimension : ℕ
as-dimension = app (λ i. rfl i) zero

abbrev in-a-face : ℕ
in-a-face = app (λ i. hcom 0 1 zero [ i = 0 ↦ _. zero ]) zero

abbrev as-cofibration : Type 0
as-cofibration = app1 (λ φ. [ φ ] → ℕ) zero

abbrev under-vproj : ℕ
under-vproj = app (λ v. vproj 0 v zero) _

abbrev under-elim-as : ℕ
under-elim-as = app (λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]) _

abbrev app2 : {{A B : Type 0}} → (A → B) → A → ℕ
app2 f a = zero

abbrev tuple-pattern-λ : ℕ
tuple-pattern-λ = app2 (λ x. λ (a , b). a) zero
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let msg = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap_or_else(|| {
            panic!(
                "no report for {n}: {:?}",
                decls
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        d.errors[0].words().into_owned()
    };
    // `𝕀` and `𝔽` are no values of an implicit: these three are definite, and advise no edit to it
    for (n, head, whole) in [
        (
            "as-dimension",
            "app",
            "a dimension (`0`, `1` or an interval variable) is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝕀`: a λ binds an interval variable only where `(i : 𝕀) → …` or a path (extension) type is expected",
        ),
        (
            "in-a-face",
            "app",
            "an interval variable is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝕀`: a λ binds an interval variable only where `(i : 𝕀) → …` or a path (extension) type is expected",
        ),
        (
            "as-cofibration",
            "app1",
            "a cofibration is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝔽`: a λ binds a cofibration variable only where `(φ : 𝔽) → …` is expected",
        ),
    ] {
        assert_eq!(msg(n), whole.replace("HEAD", head), "{n}");
    }
    // a V type and a data type are: whose implicit it is and how to give it. (Nothing in these applications decides it: where a
    // later argument does, the check waits for that, spec §4.5.)
    for (n, binder, head, begins) in [
        (
            "under-vproj",
            "A",
            "app",
            "`vproj` projects from an element of a V type, but this has a type not yet determined here",
        ),
        (
            "under-elim-as",
            "A",
            "app",
            "`elim … as` needs a scrutinee of a data type, but this one has a type not yet determined here",
        ),
        // (the inner λ is the outer one's body: it meets the codomain)
        (
            "tuple-pattern-λ",
            "B",
            "app2",
            "this λ is checked against a type not yet determined here",
        ),
    ] {
        let m = msg(n);
        assert!(m.starts_with(begins), "{n}: {m}");
        assert!(
            m.contains(&format!("(the implicit argument {{{binder}}} of `{head}`)"))
                && m.contains(&format!("; give it as `{head} {{{binder} = …}}`")),
            "{n}: {m}"
        );
    }
    // (where that implicit was introduced is one of the error's places: s7 §7.2's `related`)
    for (n, binder, head) in [
        ("under-vproj", "A", "app"),
        ("under-elim-as", "A", "app"),
        ("tuple-pattern-λ", "B", "app2"),
    ] {
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        match d.errors[0].related.as_slice() {
            [crate::elab::error::Related::Introduced { name, describe, at }] => {
                assert!(
                    msg(n).contains(&format!("{name} ({describe})")),
                    "{n}: {}",
                    msg(n)
                );
                assert_eq!(
                    describe,
                    &format!("the implicit argument {{{binder}}} of `{head}`")
                );
                // (the application's text, which begins at its head)
                assert!(
                    src[at.start as usize..at.end as usize].starts_with(&format!("{head} ")),
                    "{n}"
                );
            }
            other => panic!("{n}: {other:?}"),
        }
    }
}

/// A type mismatch that shows unsolved metavariables, where the solver has no reason of its own
/// to give, says whose each one is; one whose sides show none says nothing more.
#[test]
fn a_mismatch_showing_metavariables_says_whose_they_are() {
    let src = format!(
        "{NAT}
data Pair (A B : Type 0) : Type 0 where
  pair : A → B → Pair A B

abbrev apply : {{A B : Type 0}} → (A → B) → A → B
apply f a = f a

abbrev shows-two : Pair Bool ℕ → ℕ
shows-two p = apply p zero

abbrev apply5 : {{A B C D E : Type 0}} → (A → B → C → D → E) → A → ℕ
apply5 f a = zero

abbrev shows-five : Pair Bool ℕ → ℕ
shows-five p = apply5 p zero

abbrev shows-hole : Pair Bool ℕ → ℕ
shows-hole p = apply {{A = ?}} p zero

abbrev flag : Bool
flag = true

abbrev shows-none : ℕ
shows-none = flag
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let msg = |n: &str| {
        let d = decls.iter().find(|d| d.name == n).unwrap();
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::TypeMismatch, "{d:?}");
        d.errors[0].message.finding()
    };
    let m2 = msg("shows-two");
    assert!(m2.starts_with("expected type `?0 p → ?1 p`, but this has type `Pair Bool ℕ` — here `?0` is the implicit argument {A} of `apply` (introduced at "), "{m2}");
    assert!(
        m2.contains("), `?1` is the implicit argument {B} of `apply` (introduced at "),
        "{m2}"
    );
    // more than four: the rest are counted; a hole is named as one
    let m5 = msg("shows-five");
    assert!(
        m5.contains("`?3` is the implicit argument {D} of `apply5`"),
        "{m5}"
    );
    assert!(m5.contains(", and 1 more"), "{m5}");
    // (as data all five are listed, each with what it is: the report's `related`, s7 §7.2)
    let five = decls.iter().find(|d| d.name == "shows-five").unwrap();
    let listed: Vec<(&str, &str)> = (five.errors[0].related.iter())
        .map(|r| match r {
            crate::elab::error::Related::Introduced { name, describe, .. } => {
                (name.as_str(), describe.as_str())
            }
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(listed.len(), 5, "{listed:?}");
    assert_eq!(
        listed[4],
        ("?4", "the implicit argument {E} of `apply5`"),
        "{listed:?}"
    );
    let mh = msg("shows-hole");
    assert!(mh.contains("`?0` is the hole at "), "{mh}");
    assert_eq!(
        msg("shows-none"),
        "expected type `ℕ`, but this has type `Bool`"
    );
    // (and the two sides as data, as printed: the report's `expected` and `actual`, s7 §7.2)
    let sides = |n: &str| {
        let e = &decls.iter().find(|d| d.name == n).unwrap().errors[0];
        (e.expected(), e.actual())
    };
    assert_eq!(
        sides("shows-none"),
        (Some("ℕ".to_string()), Some("Bool".to_string()))
    );
    assert_eq!(
        sides("shows-two"),
        (
            Some("?0 p → ?1 p".to_string()),
            Some("Pair Bool ℕ".to_string())
        )
    );
    // ("this constructor builds a `D`, but the expected type is `T`" carries `T` as
    // `expected` and `D` as `actual`)
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌⊕◌\ndata Big : Type 1 where\n  big : Big\n  ◌⊕◌ : Big → Big → Big\n\nabbrev app : {A : Type 0} {B : A → Type 0} → ((a : A) → B a) → (a : A) → B a\napp f a = f a\n\nabbrev s : ℕ\ns = let x = app (big ⊕◌) big in zero\n";
    let decls = with(src, |c| c.decls.clone());
    let e = &decls.iter().find(|d| d.name == "s").unwrap().errors[0];
    assert!(
        e.message
            .finding()
            .starts_with("this constructor builds a `Big`, but the expected type is `?1`"),
        "{}",
        e.message.finding()
    );
    assert_eq!(
        (e.expected().as_deref(), e.actual().as_deref()),
        (Some("?1"), Some("Big"))
    );
}

/// Two types that part past what a message prints of each, 4,096 bytes: the clause in front still says where. The two are printed a second time, as
/// far as a goal's text goes, for that question alone; the sentence quotes them as it did. Where the two part past that cap too, the message is what it was.
#[test]
fn two_types_that_part_past_a_messages_cap_are_told_where() {
    // `n` arguments alike, each of sixty bytes and a space, and then the one that differs
    const OTHER: &str = "another-constructor-whose-name-is-sixty-bytes-long-to-fill-a";
    let text = |n: usize| {
        let arrows = "ℕ → ".repeat(n + 1);
        let same = format!("{OTHER} ").repeat(n);
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  {OTHER} : ℕ\n\ndata F : {arrows}Type 0 where\n  mk : F {same}zero\n\n\
             abbrev wrong : F {same}zero → F {same}(suc zero)\nwrong x = x\n"
        )
    };
    let said = |n: usize| {
        let decls = with(&text(n), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == "wrong").expect("wrong");
        assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
        d.errors[0].words().to_string()
    };
    let begins = "as printed, the two types differ only where one has `(suc zero)` (expected), right after `";
    // (600 bytes in: within the cap, as ever)
    let near = said(10);
    assert!(near.starts_with(begins), "{}", &near[..200]);
    // (6,000 bytes in: the pair that differs leads)
    let far = said(100);
    let leads = "compared part by part, the two types first differ where one has `suc zero` (expected) and the other has `zero` (found); ";
    assert!(
        far.starts_with(&format!("{leads}{begins}")),
        "{}",
        &far[..300]
    );
    let goes_on = format!("and the other has `zero` (found): expected type `F {OTHER} {OTHER}");
    assert!(far.contains(&goes_on), "{}", &far[..400]);
    // (the sentence's own two sides are cut where they were)
    assert_eq!(far.matches(antt_text::print::CUT_MARKER).count(), 2);
    // (90,000 bytes in)
    let beyond = said(1_500);
    assert!(
        beyond.contains("as printed, the first 4096 bytes of the two types are identical"),
        "{}",
        &beyond[..300]
    );
}

/// The parts that differ past a message's cap are printed as one writes them, if the second print is whole: an operator between its operands, no implicit argument that the text tells.
#[test]
fn the_parts_that_differ_past_a_messages_cap_are_printed_as_written() {
    const OTHER: &str = "another-constructor-whose-name-is-sixty-bytes-long-to-fill-a";
    let (arrows, same) = ("ℕ → ".repeat(101), format!("{OTHER} ").repeat(100));
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  {OTHER} : ℕ\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : {{A : Type 0}} → A → A → ℕ\na ⊕ b = zero\n\n\
         data F : {arrows}Type 0 where\n\nwrong : (n : ℕ) → F {same}n → F {same}(n ⊕ n)\nwrong n x = x\n"
    );
    let decls = with(&text, |c| c.decls.clone());
    let d = decls.iter().find(|d| d.name == "wrong").expect("wrong");
    let said = d.errors[0].words().to_string();
    let leads =
        "compared part by part, the two types first differ where one has `n ⊕ n` (expected)";
    let goes_on = "; as printed, the two types differ only where one has `(n ⊕ n)` (expected)";
    assert!(
        said.starts_with(leads) && said.contains(goes_on),
        "{said:.300}"
    );
}

/// A refusal that quotes two long sides begins with where the two first differ as printed
/// (`report::where_they_differ`, s7 §7.2), and its own sentence follows whole: a term whose own
/// type meets another expected type, a constructor at the wrong index, a boundary, and a
/// comparison that failed late.
#[test]
fn a_refusal_that_quotes_two_long_sides_begins_with_where_they_differ() {
    const F: &str = "AFamilyOverTwoNaturalNumbersWithAVeryLongName";
    const TWELVE: &str =
        "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))";
    const THIRTEEN: &str =
        "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))";
    // (`ℕ` has a third constructor, without which the closed terms would be shown in digits, which are short)
    let src = format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
  other : ℕ

data {F} : ℕ → ℕ → Type 0 where
  mk : (n m : ℕ) → {F} n m

abbrev takes : (n : ℕ) → {F} (suc (suc n)) (suc n) → ℕ
takes n p = zero

abbrev only : (n : ℕ) → {F} (suc (suc n)) n → ℕ
only n p = takes n p

abbrev index : {F} zero ({TWELVE})
index = mk zero ({THIRTEEN})

abbrev face : (i : 𝕀) → ℕ [ i = 0 ↦ {TWELVE} | i = 1 ↦ {TWELVE} ]
face = λ i. {THIRTEEN}

abbrev app3 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
app3 x f = zero

abbrev a1 : {F} (suc (suc zero)) zero
a1 = mk _ _

abbrev a2 : ℕ → {F} (suc (suc zero)) (suc zero)
a2 n = mk _ _

abbrev late : ℕ
late = app3 a1 a2
"
    );
    let decls = with(&src, |c| c.decls.clone());
    for (name, begins) in [
        (
            "only",
            format!(
                "as printed, the two types differ only where one has `(suc n)` (expected), right after `{F} (suc (suc n))`, and the other has `n` (found): expected type `{F} (suc (suc n)) (suc n)`, but this has type `{F} (suc (suc n)) n`"
            ),
        ),
        (
            "index",
            format!(
                "as printed, the two indices differ only where one has `(suc zero)` (the constructor's), right after `suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc`, and the other has `zero` (the expected type's): this `mk` lands at index `{THIRTEEN}` (position 2) but the expected type `{F} zero ({TWELVE})` has `{TWELVE}` there"
            ),
        ),
        (
            "face",
            format!(
                "as printed, the two values differ only where one has `(suc zero)` (found), right after `suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc`, and the other has `zero` (required): on the face `i = 0` this λ's body is `{THIRTEEN}`, but the extension (path) type requires `{TWELVE}` there"
            ),
        ),
        (
            "late",
            format!(
                "as printed, the two sides differ only where one has `(suc zero)` (left), right after `{F} (suc (suc zero))`, and the other has `zero` (right): `{F} (suc (suc zero)) (suc zero)` ≟ `{F} (suc (suc zero)) zero`: does not hold (this comparison"
            ),
        ),
    ] {
        let d = decls.iter().find(|d| d.name == name).expect("declared");
        let m = &d.errors[0].message.finding();
        assert!(m.starts_with(&begins), "{name}: {m}");
    }
}

/// Refusals say before their own sentence what their two sides compute to
/// (`report::what_they_compute_to`, s7 §7.2): short normal forms whole, also where the quoted side
/// was cut, long ones where they differ, and a step limit that ran out, in words. Nothing is said
/// where unfolding leaves the differing parts beginning as they did, or beside a hole.
#[test]
fn a_refusal_begins_with_what_its_two_sides_compute_to() {
    const F: &str = "AFamilyOverOneNaturalNumberWithAVeryVeryLongName";
    // (successors on a variable, whose text is longer than a message quotes: on `zero` they would be shown in digits)
    let long = format!("{}n{}", "suc (".repeat(900), ")".repeat(900));
    let src = format!(
        "{NAT}
data Eq (A : Type 0) (x : A) : A → Type 0 where
  refl : Eq A x x

abbrev Same : ℕ → ℕ → Type 0
Same a b = Eq ℕ a b

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev two : ℕ
two = suc (suc zero)

abbrev four : ℕ
four = plus two two

abbrev ack : ℕ → ℕ → ℕ
ack zero n = suc n
ack (suc m) zero = ack m (suc zero)
ack (suc m) (suc n) = ack m (ack (suc m) n)

data {F} : ℕ → Type 0 where
  mk : (n : ℕ) → {F} n

abbrev have : (n : ℕ) → {F} (plus n two)
have n = mk _

abbrev stuck : (n : ℕ) → Eq ℕ (plus n zero) n
stuck n = refl

abbrev slow-side : Eq ℕ (suc (ack four four)) zero
slow-side = refl

abbrev mode : (n : ℕ) → {F} (plus two n)
mode n = have n

abbrev face : (n : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ plus n zero | i = 1 ↦ n ]
face n = λ i. n

abbrev into : (n : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ plus n zero ]) → ℕ
into n i x = zero

abbrev subtype : (n : ℕ) → (i : 𝕀) → ℕ
subtype n i = into n i n

abbrev konst : ℕ → ℕ → ℕ
konst a b = b

abbrev cut-side : (n : ℕ) → Eq ℕ (konst ({long}) (suc zero)) zero
cut-side n = refl

abbrev same-parts : (n : ℕ) → Same n n → Same n (suc n)
same-parts n e = e

abbrev hole : (n : ℕ) → Eq ℕ (plus n ?) (suc n)
hole n = refl
"
    );
    let decls = with(&src, |c| c.decls.clone());
    // (`{F}` stands for the family's long name)
    for (name, begins) in [
        (
            "stuck",
            "computed as far as they go, the two indices are `plus n 0` (the constructor's) and `n` (the expected type's): this `refl` lands at index `plus n 0` (position 1) but the expected type `Eq ℕ (plus n 0) n` has `n` there",
        ),
        (
            "slow-side",
            "what the two indices compute to is not shown, because one could not be computed (the constructor's: computing it took more than 200000 steps): this `refl` lands at index `suc (ack four four)` (position 1) but",
        ),
        (
            "cut-side",
            "computed as far as they go, the two indices are `1` (the constructor's) and `0` (the expected type's): this `refl` lands at index `konst (suc (suc",
        ),
        (
            "mode",
            "as printed, the two types first differ where one has `two` (expected), right after `{F} (plus`, and the other has `n` (found); computed as far as they go, the two types differ only where one has `suc (suc n)` (expected) and the other has `plus n 2` (found): expected type `{F} (plus two n)`, but this has type `{F} (plus n two)`",
        ),
        (
            "face",
            "computed as far as they go, the two values are `n` (found) and `plus n 0` (required): on the face `i = 0` this λ's body is `n`, but the extension (path) type requires `plus n 0` there",
        ),
        (
            "subtype",
            "computed as far as they go, the two values are `n` (found) and `plus n 0` (required): on the face `i = 0` this term is `n`, but its type `… [ i = 0 ↦ … ]` requires `plus n 0` there",
        ),
        (
            "same-parts",
            "expected type `Same n (suc n)`, but this has type `Same n n`",
        ),
        (
            "hole",
            "this `refl` lands at index `plus n (?0 n)` (position 1) but",
        ),
    ] {
        let d = decls.iter().find(|d| d.name == name).expect("declared");
        let m = &d.errors[0].message.finding();
        assert!(m.starts_with(&begins.replace("{F}", F)), "{name}: {m}");
    }
}

/// Eight more wordings that print a type carry it as data (the report's
/// `expected` and `actual`, s7 §7.2). This checks four that say "has type `T`" (a term where a
/// type is wanted, a variable where a dimension is wanted, `.2` on what is no tuple, a number
/// applied to an argument) and the one that prints both sides (a path constructor short of its
/// dimension); "lands at index …" is checked in tests/determined.rs.
#[test]
fn wordings_that_print_a_type_carry_it_as_data() {
    let src = format!(
        "{NAT}
abbrev not-a-type : zero
not-a-type = zero

abbrev line : (i : 𝕀) → ℕ
line i = zero

abbrev at-a-number : ℕ → ℕ
at-a-number n = line n

abbrev third : ℕ
third = zero.2

abbrev applied : ℕ → ℕ
applied n = n n

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev short : S¹
short = loop
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let first = |n: &str| {
        let d = decls
            .iter()
            .find(|d| d.name == n)
            .unwrap_or_else(|| panic!("no report for {n}"));
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        d.errors[0].clone()
    };
    let e = first("not-a-type");
    assert_eq!(e.message.finding(), "expected a type, but `0` has type `ℕ`");
    assert_eq!(
        (e.expected().as_deref(), e.actual().as_deref()),
        (None, Some("ℕ"))
    );
    let e = first("at-a-number");
    assert_eq!(
        e.message.finding(),
        "a dimension (`0`, `1` or an interval variable) is expected, but this has type `ℕ`"
    );
    assert_eq!(
        (e.expected().as_deref(), e.actual().as_deref()),
        (None, Some("ℕ"))
    );
    let e = first("third");
    assert_eq!(
        e.message.finding(),
        "`.2` projects from a `×` type or a record, but this has type `ℕ`"
    );
    assert_eq!(
        (e.expected().as_deref(), e.actual().as_deref()),
        (None, Some("ℕ"))
    );
    // (both sides: what the application has is `actual`, what is expected of it `expected`)
    let e = first("short");
    assert_eq!(e.expected().as_deref(), Some("S¹"));
    let got = e.actual().expect("the application's own type");
    assert!(
        e.message
            .finding()
            .contains(&format!("has type `{got}`, but `S¹` is expected")),
        "{}",
        e.message.finding()
    );
    let e = first("applied");
    assert_eq!(
        e.message.finding(),
        "this is applied to an argument but has type `ℕ`, which is not a function or extension (path) type"
    );
    assert_eq!(
        (e.expected().as_deref(), e.actual().as_deref()),
        (None, Some("ℕ"))
    );
}

/// A constructor is checked beneath the binders of an expected function type, which supply the fields that it is short of (§4.5). A
/// refusal there shows the whole type, whose own binders explain its variables, and not what stands beneath them.
#[test]
fn a_constructors_refusal_beneath_the_expected_types_binders_shows_the_whole_type() {
    let src = format!(
        "{NAT}
data Eq (x y : ℕ) : Type 0 where
  same : Eq x y

abbrev Each : Type 0
Each = (x y : ℕ) → Eq x y

abbrev other : Each
other = zero

abbrev written : (x y : ℕ) → Eq x y
written = zero

abbrev none : (x : ℕ) → Type 0
none = zero
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let first = |n: &str| {
        let d = (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        (
            d.errors[0].kind.clone(),
            d.errors[0].message.finding().to_string(),
        )
    };
    let (k, m) = first("other");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert_eq!(
        m,
        "`zero` is not a constructor of `Eq`, the data type that the expected type `Each` ends in: it is a constructor of `ℕ` — computed, `Each` reads `(x : ℕ) → (y : ℕ) → Eq x y`"
    );
    let (k, m) = first("written");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert!(
        m.contains("the expected type `(x : ℕ) → (y : ℕ) → Eq x y` ends in"),
        "{m}"
    );
    let (k, m) = first("none");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert!(m.ends_with("`, which does not end in a data type"), "{m}");
}

/// A path constructor that lacks arguments or dimensions is advised a λ where one serves, and the added dimension is not called an implicit argument.
#[test]
fn a_short_path_constructor_is_advised_a_lambda() {
    let src = format!(
        "{NAT}
data Tr (A : Type 0) : Type 0 where
  tr : A → Tr A
  sq : (x y : Tr A) → Path (Tr A) x y

data Su (A : Type 0) : Type 0 where
  n s : Su A
  me : A → Path (Su A) n s

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} x y = Path A x y

blank : (y : Tr ℕ) → Path (Tr ℕ) y y
blank = #1

tuple : (A : Type 0) (a : A) (p : (i : 𝕀) → Su (_ × _) [ i = 0 ↦ n | i = 1 ↦ s ]) → p ≡ (#2) → ℕ
tuple A a p h = zero

data Lp (A : Type 0) : Type 0 where
  b : Lp A
  lp : Path (Lp A) b b

line : (F : 𝕀 → Type 0) → (i : 𝕀) → Lp (F i) [ i = 0 ↦ b | i = 1 ↦ b ]
line F = #3

data D : Type 0 where
  d : ℕ → D
  dd : (y : ℕ) → Path D (d y) (d y)

abbrev of_one : {{x : D}} → ((y : ℕ) → Path D x x) → ℕ
of_one _ = zero

callers : ℕ
callers = of_one dd
"
    );
    let first = |[one, two, three]: [&str; 3], n: &str| {
        let src = src.replace("#1", one).replace("#2", two);
        let decls = with(&src.replace("#3", three), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == n).expect("a report");
        (d.status, d.errors.first().map(|e| e.words().into_owned()))
    };
    let short = ["sq _", "me (a, a)", "lp"];
    for n in ["blank", "tuple", "line"] {
        let said = first(short, n).1.expect(n);
        assert!(said.contains("write a λ"), "{said}");
        let followed = ["λ y. sq _ y", "λ i. me (a, a) i", "λ i. lp i"];
        assert_eq!(first(followed, n), (Status::Admitted, None), "{n}");
    }
    let said = first(short, "line").1.expect("refused");
    assert!(said.contains("it is a dimension for which"), "{said}");
    // (no λ serves where the blank is the caller's)
    let said = first(short, "callers").1.expect("refused");
    assert!(!said.contains("write a λ"), "{said}");
}

/// A refused call is told of a constructor among its arguments only if that one lacks an argument.
#[test]
fn a_call_is_told_of_a_constructor_only_if_it_is_short() {
    let src = format!(
        "{NAT}
abbrev U : Type 0
U = Unit

data T : Type 0 where
  mk : ℕ → {{u : U}} → T

abbrev apply : {{A B : Type 0}} → (A → B) → A → B
apply f a = f a

short : T
short = apply mk zero

whole : ℕ
whole = apply (λ t. t) (mk zero)

data V : ℕ → Type 0 where
  cons : ℕ → {{n : ℕ}} → V n → V (suc n)

abbrev apply2 : {{A B C : Type 0}} → (A → B → C) → A → B → C
apply2 f a b = f a b

argument : (n : ℕ) → V n → V (suc n)
argument n v = apply2 cons zero v
"
    );
    let told = |n: &str| {
        let decls = with(&src, |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == n).expect("a report");
        d.errors[0].words().contains("lacks an explicit argument")
