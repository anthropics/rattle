



















                    assert_eq!(alone, promised, "{} at {steps} steps", file.display());
                    let (alone, promised) = (said(&text, false, steps), said(&text, true, steps));
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (suc k) = k\n\nabbrev up : ℕ → ℕ\nup zero = zero\nup (suc n) = pred (up n)\n\n{proof}"
                "from Low use N, z, k\n\na : N\na = k z\n".into(),
                (p.errors[0].limit, TAKEN.get())
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                .decls
                .iter()
                .map(|d| format!("{:?} {:?}", d.status, d.record));
                cache: Some(Cache { dir, threads: 0 }),
                cache: Some(Cache { dir, threads: 0 }),
                dirs.push(path);
                files.push(path);
                for steps in [it * 2 / 3, it, it + it / 8, it + it / 3] {
                name.clone(),
                places: (jobs > 1).then(|| std::sync::Arc::new(places) as _),
                }
            "from Base use N\nfrom Low use val\n\nunfoldable pub f : N\nf = val\n",
            "from Base use N\nfrom Mid use f\n\nabbrev pub g : N\ng = f\n",
            "Mid",
            "Up",
            &format!("{top}\nc : N\nc = let f = t in z\n\nabbrev d : N\nd = let f = t in c\n");
            (
            ("Low".to_string(), low),
            ("Top".to_string(), top.to_string()),
            (said, super::carried::files(&room.0.join(dir)))
            (Vec::from_iter(told), ROUNDS.get())
            )
            );
            ..CheckOptions::on(stack)
            // (room for two walks)
            [it.kernel, it.elaboration]
            cache: Some(Cache { dir, threads: 0 }),
            check_modules(&roots, &mut MemoryModules(texts), opts).expect("it opens");
            crate::session::GIVEN.get()
            for &it in tasks.iter().rev().take(3).chain(middle) {
            format!("pub data N : Type 0 where\n  z : N\n\npub k : ({binder} : N) → N\nk n = n\n");
            format!("pub data N : Type 0 where\n  z : N\n\npub k : ({binder} : N) → N\nk n = n\n");
            format!("{:?}", (&d.name, d.status, &d.steps, words, &d.noted))
            HELPERS.set(helpers);
            HELPERS.set(Some(0));
            if path.is_dir() {
            let c = check_modules(&["Top".to_string()], &mut texts, opts).expect("it opens");
            let checked = crate::session::check_file_with(&text, opts);
            let it = &d.steps.largest_task;
            let middle = tasks.get(tasks.len() / 2);
            let mut tasks = said(&text, false, 1_000_000).1;
            let mut texts = MemoryModules(texts.into_iter().collect());
            let opts = CheckOptions {
            let opts = CheckOptions {
            let opts = crate::session::CheckOptions::on(stack);
            let p = checked.decls.iter().find(|d| d.name == "p").expect("p");
            let path = entry.expect("an entry").path();
            let places = Threads::new(jobs, || Some(512 << 20));
            let said = said_of_top(room.0.join(dir), top, helpers);
            let stack = antt_terms::StackBudget::at_thread_entry(bytes);
            let text = format!(
            let text = std::fs::read_to_string(file).expect("a text");
            let told = top
            let top = c.modules.iter().find(|m| m.name == "Top").expect("checked");
            let words = Vec::from_iter(d.errors.iter().map(|e| e.words()));
            session_wanted: false,
            STOPPED_ONCE.set(stopped);
            tasks.dedup();
            tasks.sort_unstable();
            }
            }
            } else if path.extension().is_some_and(|it| it == "antt") {
            };
            };
        ")".repeat(100)
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P (n : ℕ) : Type 0 where\n\np : P ({}zero{}) → ℕ\np _ = zero\n",
        "from Base use N, z, s\n\ndata Tag (a : N) : Type 0 where\n  tag : Tag a\n\nabbrev up : N → N\nup z = z\nup (s n) = s (up n)\n\nboth : (l : N) → Tag (up l) → Tag l → N\nboth l t u = z\n\none : (l : N) → Tag (up l) → N\none l t = z\n\nt : (h : (N → N) → N) (u : Tag (up (h (λ a. a)))) (v : Tag (h (λ b. b))) → Tag (both _ u v) → (x : N) → Tag (up x) → N\nt h u v w x y = one _ y\n",
        "from Base use N, z\n\nsh : N → N\nsh n = n\n\nt : (g : N → N) (φ : 𝔽) (v : hcom 0 1 N [ φ ↦ _. N ]) → Id N (g (cap v)) z → N\nt g φ v h = unfold sh in z\n",
        "suc (".repeat(100),
        (
        (
        ("Base", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        ("Low", "from Base use N, z\n\nabbrev pub val : N\nval = z\n"),
        ("Top", top),
        ((session, "Elaborating"), (round, "it."), NOT_FOR_A_BODY),
        ((tables, "Shared"), (part, "self."), NOT_FOR_A_PART),
        ((tables, "Table"), (hand, "self."), NOT_FOR_A_HAND),
        (0..50_000).all(|k| toks.field_of(named(k)) == Some((by, k)))
        (given, super::carried::files(&room.0.join(dir)))
        (rows, decls.iter().flat_map(largest).collect())
        (said, super::carried::files(&room.0.join(dir)))
        (said, super::carried::files(&room.0.join(dir)))
        ),
        ),
        .collect()
        .filter(|field| !named(field) && !listed.split_whitespace().any(|it| it == *field))
        .filter(|line| !line.trim_start().starts_with(['/', '#']) && !line.starts_with("     "))
        .filter_map(|line| line.split_once(':')?.0.split(' ').next_back())
        .map(|(dir, helpers)| said_of_top(room.0.join(dir), top, helpers));
        // (a body and a definition that unfolds cite `t` while it is promised)
        ];
        after.any(|it| !it.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(admitted, "{:?}", alone.0);
        assert!(all.into_iter().all(|it| it.join().expect("no panic")));
        assert!(alone == helped, "{top}");
        assert_eq!(said(&text, false, steps), said(&text, true, steps));
        assert_eq!(undecided(of, code, listed), [""; 0], "{}", of.1);
        check(dir, "m", helpers)
        check(dir, "m", vec!["Low".into()], 1);
        check(dir, "n", None);
        check(dir, "n", tops.clone(), 1);
        for entry in std::fs::read_dir(dir).expect("a folder") {
        HELPERS.set(helpers);
        HELPERS.set(promised.then_some(0));
        include_str!("../elab/mod.rs"),
        include_str!("../session.rs"),
        let [alone, helped] = [("alone", None), ("helped", Some(0))].map(|(dir, helpers)| {
        let admitted = alone.0.iter().all(|it| it.starts_with("Admitted"));
        let all = Vec::from_iter((0..4).map(|by| it.spawn(move || names(by))));
        let bad = format!("{head}\nq : N\nq = z\n\nabbrev bad : Id N g z\nbad = refl\n");
        let bytes = 8 << 20;
        let c = check_modules(&["Top".to_string()], &mut texts, opts).expect("it opens");
        let decls = check_file_with(&text, CheckOptions::under(limits)).decls;
        let dir = room.0.join(dir);
        let dir = room.0.join(dir);
        let given = check(dir, "m", tops.clone(), jobs);
        let good = format!("{head}\nabbrev a : N\na = g\n");
        let largest = |d: &DeclReport| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
        let low =
        let low =
        let mut after = code.split(&whole).skip(1);
        let mut texts = MemoryModules(texts.into_iter().collect());
        let named = |k| toks.field_passed_over("x", (by, k, 0), crate::span::Span::at(0));
        let opts = CheckOptions {
        let room = super::axioms::Room::new("filed-alike");
        let row = |d: &DeclReport| {
        let rows = decls.iter().map(row).collect();
        let said = said_of_top(room.0.join(dir), top, helpers);
        let said = said_of_top(room.0.join(dir), top, helpers);
        let said = |d: &crate::session::DeclReport| format!("{:?} {:?}", d.status, d.noted);
        let texts = [
        let texts = tops.iter().map(top).chain([("Low".into(), low)]).collect();
        let thread = std::thread::Builder::new().stack_size(bytes).spawn(move || {
        let top =
        let top = c.modules.iter().find(|m| m.name == "Top").expect("checked");
        let top = |name: &String| {
        let whole = format!("{of}{field}");
        pub skipped : Id _ a a → N\nskipped e = bad\n\npub refused : Id _ a a → Id N z (s z)\nunfolding a\nrefused e = cc\n";
        said_of_top(room.0.join(dir), &bad, helpers)
        said_of_top(room.0.join(dir), &good, None);
        thread.expect("a thread").join().expect("no panic")
        Vec::from_iter(top.decls.iter().map(said))
        while let Some(file) = files.get(next.fetch_add(1, Relaxed)) {
        }
        }
        })
        })
        });
        });
        };
        };
        };
        };
    (between(text, &format!("struct {name} {{"), "\n}\n").lines())
    (code, of): (&str, &str),
    (text, name): (&'static str, &str),
    );
    );
    // (a short text, whose term is too deep for the thread's stack)
    // (one for `k`, one for the three)
    ] {
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(alone == helped);
    assert!(alone == helped);
    assert!(alone.0.iter().all(|it| it.contains("Low.k")), "{alone:?}");
    assert!(alone.0.iter().all(|it| it.starts_with("Admitted")));
    assert!(alone.0[3].starts_with("Skipped") && alone.0[4].starts_with("Rejected"));
    assert!(alone.1 == on_threads.1);
    assert!(alone[1].starts_with("Admitted"), "{alone:?}");
    assert!(alone[2].starts_with("Rejected"), "{alone:?}");
    assert!(files.len() > 1_000);
    assert!(on_threads.0[1] < 3, "{:?}", on_threads.0);
    assert_eq!((alone.0, alone.1, 2), (helped.0, 0, helped.1));
    assert_eq!((alone.0, on_threads.0[0]), ([0, 0], 11));
    assert_eq!(alone, helped);
    assert_eq!(alone, helped);
    assert_eq!(run(deep, None), (Some(Limit::Stack), [1, 0]));
    assert_eq!(run(plain(), None), (None, [1, 0]));
    assert_eq!(run(plain(), Some(Limit::Body)), (None, [0, 1]));
    assert_eq!(run(plain(), Some(Limit::Steps)), (None, [1, 0]));
    assert_ne!(said(&text, false, 100), said(&text, false, 1_300));
    axioms derived fields data_sigs data_dir entered entered_as in_blocks rows_of_definitions rows_of_other_items reach around
    declared_parts opened declared_here";
    file kept next_rebinds next_binds next_walked next_patterns_read next_blocks_bind sealed_as free_names row_index group_reads
    first is_a_part is_a_walks rows memo came promised out_of_turn promised_names came_lately assumed reaches_a_hole
    for (of, code, listed) in [
    for steps in (1..14).map(|k| k * 100) {
    for top in [
    is_loading shown_to_the_hand noted_here watched watched_aside header_rebound group_bound cut promised_looks in_a_trial";
    judging_a_probe earlier checks may_cite privacy instances instances_read instances_brought unscoped_instances
    let (_, rest) = text.split_once(from).expect(from);
    let (mut dirs, mut files) = (vec![root], Vec::new());
    let (session, tables) = (
    let [alone, helped] = [("alone", None), ("helped", Some(0))]
    let [alone, helped] = [("alone", None), ("helped", Some(0))].map(|(dir, helpers)| {
    let [alone, helped] = [("alone", None), ("helped", Some(0))].map(|(dir, helpers)| {
    let [alone, helped] = [("alone", None), ("helped", Some(0))].map(|(dir, helpers)| {
    let [alone, helped] = [("alone", None), ("helped", Some(1))].map(|(dir, helpers)| {
    let [alone, on_threads] = [("alone", 1), ("threads", 8)].map(|(dir, jobs)| {
    let check = |dir: &str, binder: &str, helpers: Option<usize>| {
    let check = |dir: &str, binder: &str, roots: Vec<String>, jobs: usize| {
    let deep = "p : ℕ\np = up 65000\n".to_string();
    let hand = between(include_str!("../elab/hand.rs"), "fn hand(", "\n    }\n");
    let head = "from Base use N, z\nfrom Up use g\n\np : N\np = z\n";
    let named = |field: &str| {
    let names = |by: u32| {
    let next = AtomicUsize::new(0);
    let one_after_another = || {
    let part = between(include_str!("../elab/parts.rs"), "fn a_part(", "\n    }\n");
    let plain = || "p : ℕ\np = ℕ\n".to_string();
    let room = super::axioms::Room::new("help-opens-late");
    let room = super::axioms::Room::new("record-below");
    let room = super::axioms::Room::new("refusal-alike");
    let room = super::axioms::Room::new("signature-alike");
    let room = super::axioms::Room::new("stale-elsewhere");
    let room = super::axioms::Room::new("turn-out-stale");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let round = between(include_str!("../session/ahead.rs"), "impl Round {", "\n}\n");
    let run = |proof: String, stopped: Option<Limit>| {
    let text = format!(
    let text = text.to_string();
    let texts = [
    let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
    let toks = crate::token::lex("").expect("it lexes");
    let top = "from Base use N, z, s\n\nabbrev pub W : Type 0\nW = N\n\npub a : W\na = z\n\nabbrev bad : N\nbad = N\n\n\
    let top = "from Base use N, z, s\n\nrecord One {π} : Type π where\n\nrecord Bx {π} (n : N) : Type π where\n\nrecord Cl : Type 0 where\n\ninstance abbrev cl : Cl\ncl = record {}\n\nmk {π} : {A : Type 0} → (A → One {π} × N) → A → One {π} → (n : N) → Bx {π} n\nmk f a o n = record {}\n\nun {π} : Bx {π} z → N\nun x = z\n\nt : (o : One {1}) (r : N) → Id N (un {1} (mk (λ a. elim r [ z ↦ (o, z) | s n ↦ (o, n) ]) r o z)) z → N\nt o r p = z\n";
    let top = "from Base use N, z\n\nf : N\nf = z\n\nrecord R (f : N) : Type 0 where\n  g : Id N f assumption\n";
    let top = "from Low use N, z, k\n\na : N\na = k z\n\nb : N\nb = k a\n\nc : N\nc = k b\n";
    let tops = Vec::from_iter((0..12).map(|k| format!("Top{k}")));
    limit_felt felt_as_stated units decls info open_refused question_met fields_opened note_types counts_goals for_a_print whole_types filled gather
    listed: &str,
    log rows_walked_by_place numbers missed asked_of_the_unopened asked_around instances_in_scope holes_of_the_group supposed watch watches noted is_a_hand
    looked_at walked asked_outside header_warnings tactic_calls covered brought_as_path qualifiers_like_modules reads_missing
    names_pass instances_pass door shares most_levels";
    reported rests_on signatures block_uses in_a_trial opened_here bound_here stands_here
    rest.split_once(to).expect(to).0
    skipped_on_reads_unknown key_prefix pack encode lists groups loader not_entered opened_late came_upon not_read_back
    std::thread::scope(|it| (0..16).for_each(|_| _ = it.spawn(one_after_another)));
    std::thread::scope(|it| {
    use crate::elab::error::Limit;
    use crate::session::ahead::{HELPERS, ROUNDS};
    use crate::session::ahead::{HELPERS, STOPPED_ONCE, TAKEN};
    use crate::session::{Cache, CheckOptions, MemoryModules, ahead::HELPERS, check_modules};
    use crate::session::{Cache, CheckOptions, MemoryModules, check_modules};
    use crate::session::{Cache, CheckOptions, MemoryModules, Threads, check_modules};
    use crate::session::{CheckOptions, DeclReport, ahead::HELPERS, check_file_with};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    while let Some(dir) = dirs.pop() {
    }
    }
    }
    }
    })
    })
    });
    });
    });
    });
    });
    });
    };
    };
    };
    };
    };
    };
#[ignore = "five minutes on sixteen threads: run it after a change to crates/antt-elab/src/session/ahead.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> Vec<&'static str> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What another thread begins without. Whoever adds a field decides: hand it on, or list it here.
/// `bad` is refused while `p` and `q` wait as promises. The advice on that refusal loads `Low` late and claims a name for a `use` line, so the run of `bad` is undone. The rows that `Low` brought must stay.
/// `Low` is edited and checked alone, so the files above it are expected to hold and do not. From the second on they are walked on threads, no more at once than memory allows.
/// A refusal at the stack is taken from whoever met it. One after a stop that goes by the schedule is drawn again.
/// In the first text `hcom` and `cap` share a binder in the type of `t`, and a full reading copies it when it names what `unfold … in` lifts out. In the second the blank in its type is solved
/// Of a part of the rows, what the next part has anew.
/// Of a table, what a hand has at its default, or from the stand.
/// Of the session's state, what a thread that checks a body has at its default.
/// Records that are stale on another module's item end no round, though they read what is promised. The read that is told as stale is the same with helpers and without.
/// The `elim` waits for the level of `mk`, and the words of that wait look at the instance: the run that promises and the run on a hand must both come there.
/// The fields of the struct `name` in `text` that `code` does not name after `of`, and that are not `listed`.
/// The helpers of a round share one stream of tokens, and name fields in it at once.
/// The kernel compares a body's type with the promised one in a task that one thread does not run, and that can take more steps than any other.
/// The run that promises ends with a look at the mark of `W`, which the blanks stand for. The runs that refuse the bodies stop before it.
/// The same for the surface fixtures, each at limits around some of its largest tasks.
/// The tactic's note asks whether the parameter's name is taken, which is a look at the promised `f`.
/// under an eliminator: from `u`, not from `v`.
/// What a check over the cache `dir` says of each declaration of `top`, which stands over four small modules.
/// What is said of each declaration of `text` under this step limit, with every body promised or with none; and the steps of each one's largest tasks.
const NOT_FOR_A_BODY: &str = "
const NOT_FOR_A_HAND: &str = "
const NOT_FOR_A_PART: &str = "
fn a_dear_statement_ends_alike_with_and_without_a_promise() {
fn a_record_below_a_promise_ends_alike() {
fn a_record_that_is_stale_elsewhere_settles_no_promise() {
fn a_refusal_is_filed_alike_with_and_without_a_promise() {
fn a_signature_is_read_alike_with_and_without_a_promise() {
fn a_type_is_filed_alike_with_and_without_a_promise() {
fn between(text: &'static str, from: &str, to: &str) -> &'static str {
fn each_field_is_handed_on_or_listed() {
fn fields_that_are_named_at_once_keep_their_constructors() {
fn files_that_turn_out_stale_are_made_again_on_threads() {
fn rows_that_came_for_the_help_outlast_an_undone_run() {
fn said(text: &str, promised: bool, steps: u64) -> (Vec<String>, Vec<u64>) {
fn said_of_top(dir: std::path::PathBuf, top: &str, helpers: Option<usize>) -> Vec<String> {
fn the_fixtures_end_alike_with_and_without_promises_at_small_limits() {
fn undecided(
fn which_refusals_of_a_promised_body_stand() {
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
