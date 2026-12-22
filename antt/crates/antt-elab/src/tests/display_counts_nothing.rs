














































                    bytes,
                    steps.elaboration,
                    steps.kernel,
                    steps.largest_task.elaboration,
                (name(&d.name), format!("{:?}", d.status), counted)
                ..CheckOptions::under(limits)
                ];
                allow_holes: true,
                cache: Some(cache),
                dir: room.0.join(format!("{bytes}")),
                let (steps, bytes) = (d.steps, d.memory.elaboration_peak_charged_bytes);
                let counted = [
                MemoryModules([(root[0].clone(), text.clone())].into_iter().collect());
                threads: 0,
            (m.decls.iter()).map(move |d| {
            (t.status, t.goals[0].goal_text(), held)
            ..CheckOptions::on(stack)
            .map(|(display, texts)| s.spawn(move || (display, under(display, texts, |it| it))))
            .map(|display| (display, texts.clone()))
            .map(|run| run.join().expect("it ends"))
            allow_holes: true,
            check_modules(&root, &mut modules, opts).expect("it opens");
            let (file, root) = (cache.path_of("lib.M"), ["lib.M".to_string()]);
            let cache = crate::session::Cache {
            let checked = crate::session::check_file_with(&text, CheckOptions::under(limits));
            let file = std::fs::read(file).expect("written");
            let head = crate::artifact::Header::parse(&file).expect("a head");
            let held = t.memory.elaboration_peak_charged_bytes;
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let mut modules =
            let name = |d: &str| format!("{}.{d}", m.name);
            let opts = CheckOptions {
            let t = checked.decls.last().expect("a declaration");
            Vec::from_iter(head.made_under.iter().map(|it| it.bytes_alone))
            })
            };
            };
        "clauses",
        "core",
        "cubical",
        "hits",
        "holes",
        "records",
        "signatures",
        "{TRIES}
        "{what}: steps, those of the largest task, bytes, the kernel's steps"
        ..it
        ..it
        .chain(["surface/report", "surface/accept/holes", "calls"].map(String::from));
        .collect();
        .filter(|file| file.extension().is_some_and(|it| it == "antt"))
        .flat_map(|folder| std::fs::read_dir(root.join(folder)).expect("a folder of fixtures"))
        .map(|entry| entry.expect("an entry").path())
        // (so as a module it has a file that serves other budgets too)
        [AsItIs, Mute, Long, OutOfReach, WithImplicits]
        alike(&first.1, &other, &format!("{display:?}"));
        apart, None,
        assert!(lifted.errors[0].words().contains("`k`"));
        assert!(notes.iter().any(|it| shown(&it.1.to_string())), "{notes:?}");
        assert_eq!(alone(1 << 30), [false]);
        assert_eq!(alone(held), [false]);
        assert_eq!(free.0, crate::session::Status::HasHoles);
        assert_eq!(under(held), free);
        DISPLAY.set(display);
        folds: Some(|_| true),
        heads: Some(|_| true),
        it
        it.parts_of_the_goal.push(WantedArgument { of, place });
        let (of, place) = ("lib.M0.P".into(), ArgumentPlace::FromTheEnd(0));
        let alone = |bytes| {
        let calls = checked.decls.iter().find(|d| d.name == "calls");
        let checked = check_modules(&roots, &mut modules, opts).expect("it opens");
        let checked = crate::session::check_file_with(&text, CheckOptions::on(stack));
        let checked = crate::session::check_file_with(TRIES, CheckOptions::on(stack));
        let free = under(u64::MAX);
        let held = free.2;
        let lifted = checked.decls.last().expect("a declaration");
        let mut modules = MemoryModules(roots.iter().cloned().zip(texts).collect());
        let notes = &calls.expect("a declaration").notes;
        let opts = with(CheckOptions {
        let room = super::axioms::Room::new("after-the-result");
        let roots: Vec<String> = (0..texts.len()).map(|k| format!("lib.M{k}")).collect();
        let shown = |note: &str| note.contains("others read: `calls n b`");
        let told = (checked.modules.iter()).flat_map(|m| {
        let under = |bytes| {
        lifted.goals[0].context_text()
        told.collect()
        });
        });
        };
        };
    );
    );
    ];
    alike(&plain, &folded, "folds");
    alike(&plain, &in_parts, "parts of the goal");
    alike(&plain, &with_heads, "heads");
    alike_under_every_display(vec![text.clone()]);
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(refused.is_empty(), "{refused:?}");
    assert!(shown.contains("lifted.@unfold-1"), "{shown}");
    assert!(told.len() > 5_000);
    assert_eq!(
    assert_eq!(one.len(), other.len(), "{what}");
    files.sort();
    first.1
    for (display, other) in others {
    let (deep, close) = ("Bool → F (".repeat(30), ")".repeat(30));
    let [first, others @ ..] = std::thread::scope(|s| {
    let apart = (one.iter().zip(other)).find(|(a, b)| a != b);
    let areas = [
    let folded = under(Display::AsItIs, vec![TRIES.into()], |it| CheckOptions {
    let folders = (areas.iter().map(|area| format!("surface/reject/{area}")))
    let in_parts = under(Display::AsItIs, vec![TRIES.into()], |mut it| {
    let mut files: Vec<_> = folders
    let plain = alike_under_every_display(vec![TRIES.into()]);
    let read = |file| std::fs::read_to_string(file).expect("readable");
    let refused: Vec<_> = plain.iter().filter(|d| d.1 == "Rejected").collect();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
    let shown = antt_terms::with_large_stack(move |stack| {
    let text = format!(
    let text = format!("{TRIES}{REFUSED}");
    let told = alike_under_every_display(files.iter().map(read).collect());
    let with_heads = under(Display::AsItIs, vec![TRIES.into()], |it| CheckOptions {
    use Display::{AsItIs, Long, Mute, OutOfReach, WithImplicits};
    }
    })
    });
    });
    });
    });
    });
    });
    });
  a : Bool
  f : A → F A
  it : Path (P r.a r.a) (search (idf r.proof)) r.proof
  op : A → A → A
  p : P a b
  proof : P a a
  q : Q
  semi : Semi A
  suc : ℕ → ℕ
  true false : Bool
  x : Bool
  y : Bool
  zero : ℕ
"
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a run that decides counts is the same whatever the display answers.
/// A dropped refusal of `rw`, notes of `search`, prints under clauses, and holes, one of them beside a parent instance.
/// Each declaration with its status, and what its elaboration and the kernel counted.
/// Whether these get a run for words goes by their prints.
abbrev calls : (n : ℕ) (b : Bool) → P b b
abbrev dbl : ℕ → ℕ
abbrev even : ℕ → Bool
abbrev field : (r : R) → P r.a r.a
abbrev k : ℕ → Bool → Bool
abbrev not : Bool → Bool
abbrev note : (n : ℕ) (b : Bool) → Q
again (suc n) m s c e h = rw e h
again : (n m : ℕ) (s : S) (c : Bool) → Path Bool s.x c → P c (elim m as (λ _. Bool) [ zero ↦ c | suc j ↦ s.y ]) → P s.x (elim m as (λ _. Bool) [ zero ↦ s.x | suc j ↦ s.y ])
again zero m s c e h = rw e h
any : (x y : Bool) → P x y
any x y = p
app : {A : Type 0} → (A → Q) → A → Q
app f a = f a
at : {{A : Type 0}} (b : A) → Path A b b → Q
at b x = q
burn : Path Bool (even (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))) true → Q
burn e = q
bytes (suc (suc n)) m b = w m b (first_of (search (q), search (any)))
bytes (suc zero) m b = w m b (first_of (search (q), search (any)))
bytes : (n m : ℕ) (b : Bool) → Q
bytes zero m b = w m b (first_of (search (q), search (any)))
calls (suc n) b = search (calls n _)
calls zero b = p
const REFUSED: &str = "
const TRIES: &str = "\
data Bool : Type 0 where
data F (A : Type 0) : Type 0 where
data P (a b : Bool) : Type 0 where
data Q : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
dep : (b c : Bool) (x : P (shut b) (not c)) → Path (P (shut b) (not c)) x x
dep b c x = λ i. x
eat : {A : Type 0} {x : A} → Path A x x → Q
eat a = q
even (suc n) = not (even n)
even zero = true
field r = search (idf r.proof)
fn a_goal_is_shown_alike_under_a_limit_that_the_run_just_meets() {
fn a_note_shows_the_recursive_call() {
fn a_run_for_words_leaves_nothing_behind() {
fn alike(one: &Told, other: &Told, what: &str) {
fn alike_under_every_display(texts: Vec<String>) -> Told {
fn dropped_tries_notes_and_holes_count_alike() {
fn the_refused_and_the_unfinished_fixtures_count_alike() {
fn under(display: Display, texts: Vec<String>, with: fn(CheckOptions) -> CheckOptions) -> Told {
hint : (n : ℕ) (b : Bool) → Q
hint n b = w n b (first_of (rw (lem b), search (any)))
holes (suc n) b r x = w n b ?
holes : (n : ℕ) (b : Bool) (r : R) → P b b → Q
holes zero b r x = idf ?
idf : {A : Type 0} → A → A
idf x = x
instance abbrev mon_semi : {A : Type 0} ⦃m : Mon A⦄ → Semi A
k n b = elim n [ zero ↦ not (not b) | suc m ↦ not b ]
left : (b c : Bool) (h : P b c) (o : P (shut b) c) → P b c × Q
left b c h o = (h, eat (dep b c o))
lem : (x : Bool) → Path Bool (not (not (not x))) (not x)
lem false = λ i. true
lem true = λ i. false
lifted : (m : ℕ) (b c : Bool) (e : Path Bool (not c) b) → Q × P (k m c) b
lifted m b c e = (app (λ (y : P _ b). ?) (any (unfold shut in idf {A = Bool} (shut b)) b), rw e (any _ _))
mon_semi ⦃m⦄ = m.semi
not false = true
not true = false
note n b = first_of (search (w n b (search (any, idf b))), search (q))
parent : (A : Type 0) ⦃m : Mon A⦄ (x : A) → Path A (twice x) x
parent A x = idf ?
record Mon (A : Type 0) : Type 0 where
record Noted (r : R) : Type 0 where
record R : Type 0 where
record S : Type 0 where
record Semi (A : Type 0) : Type 0 where
shut : Bool → Bool
shut b = not (not b)
t : (b : {deep}Bool{close}) → Q × Q
t b = (at b ?, burn (λ i. true))
twice : {A : Type 0} ⦃s : Semi A⦄ → A → A
twice ⦃s⦄ x = s.op x x
type Told = Vec<(String, String, [u64; 4])>;
use crate::elab::seen::{DISPLAY, Display};
use crate::session::{ArgumentPlace, CheckOptions, MemoryModules, WantedArgument, check_modules};
w : (n : ℕ) (b : Bool) → P (shut b) (k n b) → Q
w n b x = q
}
}
}
}
}
}
}
}
