// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declaration that fails only because something else was not admitted is skipped for that other's sake, whoever asked for the other thing: a
//! term, a tactic, the reading of a recursive call, the clause compiler (spec §5.7, "Skipped for another's sake"). So where a limit stopped
//! the other declaration the file's verdict is the limit's: antt could not tell.

use crate::elab::error::ElabErrorKind as EK;
use crate::report::PROBE_NOT_JUDGED_NOTE;
use crate::session::{Blame, CheckOptions, Checked, DeclReport, Status, Verdict, check_file_with};
use antt_text::digest::Hashed as _;

/// An identity type as a data family, Booleans, unary numbers, and `even big`, which takes the kernel some 50,000 steps to compute and the elaborator six times as many. The check of `slow`
/// computes it, and so does that of `after b refl`.
const PRE: &str = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\nabbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\neven (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 180 180\n\nafter : Bool → Id Bool (even big) true → Bool\nafter b p = b\n\nslow : ℕ\nslow = let p : Id Bool (even big) true = refl in zero\n\n";

/// Steps enough for everything here but `even big`.
const FEW: u64 = 10_000;

fn run(text: &str, steps: Option<u64>, allow_holes: bool) -> Checked {
    let text = text.to_string();
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let limits = steps.map_or(limits, |n| limits.with_max_steps(n));
        let opts = CheckOptions {
            allow_holes,
            ..CheckOptions::under(limits)
        };
        check_file_with(&text, opts)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
}

/// `name` was skipped, for the sake of `other` alone.
fn skipped_for(c: &Checked, name: &str, other: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Skipped, "{name}: {:#?}", d.errors);
    assert_eq!(d.depends_on_unadmitted, [other], "{name}");
    assert_eq!(d.blame(), Blame::Others, "{name}");
}

/// The limit stopped `slow`, and nothing else in the file has a fault of its own.
fn could_not_tell(c: &Checked) {
    assert_eq!(decl(c, "slow").blame(), Blame::Run);
    assert_eq!(c.verdict(), Verdict::StepLimit);
}

/// `omega` asks what each entry of its list stands for, and elaborates none before it has found its kit. Of a name that was not admitted it is told
/// nothing. It said then that the list lacks the kit, which blamed the author. The name may be a definition's, a set's, or that of a constructor (`mk`) whose
/// data type was not admitted. (These lists are no kit at any limit, so each call is wrong, and the test holds which refusal is told: after a tactic's refusal antt does not
/// weigh what the tactic would have made of the name. A kit's own lemma that a limit stopped goes the same road, in a text that is right.)
#[test]
fn a_tactics_list_names_what_a_limit_stopped() {
    let text = format!(
        "{PRE}ruleset S = slow\n\nbySet : Id ℕ zero zero\nbySet = omega S\n\nbyName : Id ℕ zero zero\nbyName = omega slow\n\ndata Dear : Type 0 where\n  mk : (let p : Id Bool (even big) true = refl in ℕ) → Dear\n\nbyConstructor : Id ℕ zero zero\nbyConstructor = omega mk\n"
    );
    let cut = run(&text, Some(FEW), false);
    skipped_for(&cut, "S", "slow");
    skipped_for(&cut, "bySet", "S");
    skipped_for(&cut, "byName", "slow");
    assert_eq!(decl(&cut, "Dear").blame(), Blame::Run);
    skipped_for(&cut, "byConstructor", "Dear");
    could_not_tell(&cut);
    // (with steps enough the list is admitted, and it is no kit: the tactic's own refusal stands)
    let whole = run(&text, None, false);
    for name in ["bySet", "byName", "byConstructor"] {
        assert_eq!(decl(&whole, name).errors[0].kind, EK::TacticRefused);
    }
}

/// The argument of a recursive call is read at the type that the induction hypothesis gives it, and a refusal there leads to the next way of
/// reading the call. The last of them was told, as `NotStructural`.
#[test]
fn a_recursive_calls_argument_names_what_a_limit_stopped() {
    let text = format!(
        "{PRE}abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\nabbrev sel : ℕ → ℕ → ℕ\nsel zero n = suc n\nsel (suc m) n = zero\n\nabbrev ptsel : (m n : ℕ) → F (sel m n)\nptsel zero n = let p : Id Bool (even big) true = refl in zero\nptsel (suc m) n = λ k. k\n\nabbrev f : (n : ℕ) → F n → ℕ → ℕ\nf zero g k = zero\nf (suc n) zero zero = zero\nf (suc n) zero (suc k) = let m : ℕ = _ in let r : ℕ = f (sel m n) (ptsel m n) k in let e : Id ℕ m zero = refl in r\nf (suc n) (suc y) k = zero\n"
    );
    assert_eq!(run(&text, None, false).verdict(), Verdict::Accepted);
    let cut = run(&text, Some(FEW), false);
    assert_eq!(decl(&cut, "ptsel").blame(), Blame::Run);
    skipped_for(&cut, "f", "ptsel");
    could_not_tell(&cut);
}

/// `text` is right: with steps enough its verdict is `whole`. So no step limit makes it refused, or gives a definition another term. It is run under a ladder of limits read off its own
/// declarations: what the dearest task of each takes, cut into `parts(name)` equal parts, and one step less than the whole. Gives each run that a limit cut short.
fn under_no_step_limit_is_it_refused(
    text: &str,
    allow_holes: bool,
    whole: Verdict,
    parts: &dyn Fn(&str) -> u64,
) -> Vec<Checked> {
    let checked = run(text, None, allow_holes);
    assert_eq!(checked.verdict(), whole);
    let mut ladder: Vec<u64> = (checked.decls.iter())
        .map(|d| (parts(&d.name), d.steps.largest_task))
        .flat_map(|(parts, task)| [(parts, task.elaboration), (parts, task.kernel)])
        .flat_map(|(parts, steps)| {
            (1..=parts)
                .map(move |k| steps * k / parts)
                .chain([steps.saturating_sub(1)])
        })
        .filter(|steps| *steps > 0)
        .collect();
    ladder.sort_unstable();
    ladder.dedup();
    let mut cut = Vec::new();
    for steps in ladder {
        let c = run(text, Some(steps), allow_holes);
        let verdict = c.verdict();
        assert!(
            verdict == Verdict::StepLimit || verdict == whole,
            "at {steps} steps: {verdict:?}"
        );
        let admitted = c.decls.iter().filter(|d| d.status == Status::Admitted);
        for name in admitted.map(|d| c.kernel_name(&d.name)) {
            let hashes = |c: &Checked| {
                let d = c.globals.lookup(&name)?;
                Some((c.globals.iface_hash(d), c.globals.body_hash(d)))
            };
            assert_eq!(hashes(&c), hashes(&checked), "{name} at {steps} steps");
        }
        cut.extend((verdict == Verdict::StepLimit).then_some(c));
    }
    cut
}

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// Whether `ℕ` stands in `c` with nothing derived for it, and `name` was skipped for that.
fn waits_for_what_is_derived(c: &Checked, name: &str) -> bool {
    let (nat, d) = (decl(c, "ℕ"), decl(c, name));
    nat.signature == crate::report::Signature::Admitted
        && nat.status == Status::Rejected
        && d.status == Status::Skipped
        && d.depends_on_unadmitted == ["ℕ"]
}

/// Where a limit stops a definition that is derived for a data type, the type stands and nothing is derived for it. The clause compiler then lacks
/// the memo for a call two constructors deep, in a function (`half`) and in a block (`a0`), and what tells two constructors apart (`none`). It told the
/// want of them as a fault of the function's.
#[test]
fn the_clause_compiler_wants_what_a_limit_stopped() {
    let text = format!(
        "{NAT}data One : ℕ → Type 0 where\n  one : One zero\n\nhalf : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nnone : One (suc zero) → One zero\nnone x = elim x [ ]\n\nmutual\n  a0 : ℕ → ℕ\n  a0 zero = zero\n  a0 (suc zero) = zero\n  a0 (suc (suc n)) = suc (a1 n)\n  a1 : ℕ → ℕ\n  a1 zero = zero\n  a1 (suc n) = a0 n\n"
    );
    let cut = under_no_step_limit_is_it_refused(&text, false, Verdict::Accepted, &|_| 24);
    for name in ["half", "none", "a0"] {
        let drawn = cut.iter().any(|c| waits_for_what_is_derived(c, name));
        assert!(drawn, "no limit drew the case for {name}");
    }
}

/// A block of functions that wants its type's memo rests on what is derived for that type. Nothing is derived for `Big`,
/// which stands at the largest universe level: the block is skipped for `Big`'s sake, and its own fault (`ga b0 = true`) is told once `Big` is mended.
#[test]
fn a_block_on_one_data_type_rests_on_what_is_derived_for_it() {
    let text = format!(
        "{NAT}data Bool : Type 0 where\n  false true : Bool\n\ndata Big : Type 16777216 where\n  b0 : Big\n  b1 : Big → Big\n\nmutual\n  ga : Big → ℕ\n  ga b0 = true\n  ga (b1 x) = gb x\n  gb : Big → ℕ\n  gb b0 = zero\n  gb (b1 b0) = zero\n  gb (b1 (b1 x)) = ga x\n"
    );
    let c = run(&text, None, false);
    assert_eq!(decl(&c, "Big").status, Status::Rejected);
    let ga = decl(&c, "ga");
    assert_eq!(ga.status, Status::Skipped, "{:#?}", ga.errors);
    assert_eq!(ga.errors[0].kind, EK::DependsOnUnadmitted);
    assert!(
        (ga.errors[0].words()).contains("mend first what is told at the declaration of `Big`"),
        "{}",
        ga.errors[0].words()
    );
}

/// Under no step limit is a recursive function refused that is right: `z`, which rests on `ap`, and `cnt`, a helper beside a hole.
#[test]
fn a_limit_in_a_recursive_function_is_no_refusal() {
    let name_alone = format!(
        "{NAT}data Eq : ℕ → ℕ → Type 0 where\n  rfl : (a : ℕ) → Eq a a\n\nabbrev ap : {{a b : ℕ}} → Eq a b → Eq (suc a) (suc b)\nap (rfl a) = rfl (suc a)\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\nabbrev z : {{n : ℕ}} → Eq (add n zero) n\nz {{n = zero}} = rfl zero\nz {{n = suc n}} = let q = z {{n = n}} in ap q\n"
    );
    let cut = under_no_step_limit_is_it_refused(&name_alone, false, Verdict::Accepted, &|_| 8);
    let for_ap = |c: &Checked| decl(c, "z").depends_on_unadmitted == ["ap"];
    assert!(cut.iter().any(for_ap), "no limit stopped `ap` alone");
    let beside_a_hole = format!(
        "{NAT}data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = px n\n\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev total : (k : ℕ) → Px k → ℕ\ntotal k q = plus ? (cnt q)\n  where\n    cnt : {{n : ℕ}} → Px n → ℕ\n    cnt {{n = zero}} p = zero\n    cnt {{n = suc n}} p = suc (cnt {{n = n}} (down n p))\n"
    );
    let cut =
        under_no_step_limit_is_it_refused(&beside_a_hole, true, Verdict::AcceptedWithHoles, &|_| 8);
    let stopped = |c: &Checked| decl(c, "total").blame() == Blame::Run;
    assert!(cut.iter().any(stopped), "no limit stopped `total`");
}

/// A sketch one of whose clauses names `down`, which the limit stopped, is skipped for `down`'s sake: as a helper, and as a member of a block.
#[test]
fn a_sketch_that_names_what_a_limit_stopped_is_skipped_for_it() {
    let px = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = let q : Id Bool (even big) true = refl in px n\n\n";
    let cnt = "cnt : {n : ℕ} → Px n → ℕ\ncnt {n = zero} p = zero\ncnt {n = suc n} p = suc (cnt {n = n} (down n p))\n";
    let indented = |by: &str| -> String { cnt.lines().map(|l| format!("{by}{l}\n")).collect() };
    let helper = format!(
        "{PRE}{px}abbrev total : (k : ℕ) → Px k → ℕ\ntotal k q = add ? (cnt q)\n  where\n{}",
        indented("    ")
    );
    let block = format!(
        "{PRE}{px}mutual\n{}  other : ℕ → ℕ\n  other zero = ?\n  other (suc n) = other n\n",
        indented("  ")
    );
    for (text, name) in [(helper, "total"), (block, "cnt")] {
        let whole = run(&text, None, true).verdict();
        assert_eq!(whole, Verdict::AcceptedWithHoles, "{name}");
        let cut = run(&text, Some(FEW), true);
        assert_eq!(decl(&cut, "down").blame(), Blame::Run, "{name}");
        skipped_for(&cut, name, "down");
        could_not_tell(&cut);
    }
}

/// A family over `ℕ`, and `down`, by which the functions below descend.
const PX: &str = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = px n\n\n";

/// A sketch that names two things which a limit stopped is skipped for the one that stands in the first constructor's clause, in whatever order the clauses
/// are written: `two` for `slow`, though `slower` is written first. `three` meets the limit itself.
#[test]
fn a_sketch_is_skipped_for_what_the_first_constructors_clause_names() {
    let text = format!(
        "{PRE}{PX}slower : ℕ\nslower = let p : Id Bool (even big) true = refl in zero\n\none : {{n : ℕ}} → Px n → ℕ\none {{n = zero}} p = ?\none {{n = suc n}} p = add (one {{n = n}} (down n p)) slow\n\ntwo : {{n : ℕ}} → Px n → ℕ\ntwo {{n = suc n}} p = add (two {{n = n}} (down n p)) slower\ntwo {{n = zero}} p = add ? slow\n\nthree : {{n : ℕ}} → Px n → ℕ\nthree {{n = zero}} p = ?\nthree {{n = suc n}} p = add (let q : Id Bool (even big) true = refl in zero) (three {{n = n}} (down n p))\n"
    );
    assert_eq!(run(&text, None, true).verdict(), Verdict::AcceptedWithHoles);
    let cut = run(&text, Some(FEW), true);
    for name in ["one", "two"] {
        skipped_for(&cut, name, "slow");
    }
    let three = decl(&cut, "three");
    assert_eq!(three.blame(), Blame::Run, "{:#?}", three.errors);
    could_not_tell(&cut);
}

/// A limit stops a sketch after its hole has been met. The limit's refusal is told, and with it the goal that had been met.
#[test]
fn the_goal_that_was_met_before_a_limit_is_told_with_the_limit() {
    let function = "cnt : {n : ℕ} → Px n → Bool → ℕ\ncnt {n = zero} p b = zero\ncnt {n = suc n} p false = suc (cnt {n = n} (down n p) false)\ncnt {n = suc n} p true = add ? (let q : Id Bool (even big) true = refl in zero)\n";
    let block = "mutual\n  cnt : {n : ℕ} → Px n → ℕ\n  cnt {n = zero} p = zero\n  cnt {n = suc n} p = suc (cnt {n = n} (down n p))\n  other : ℕ → ℕ\n  other zero = add ? (let q : Id Bool (even big) true = refl in zero)\n  other (suc n) = other n\n";
    for (what, declared, holed) in [("a function", function, "cnt"), ("a block", block, "other")] {
        let text = format!("{PRE}{PX}{declared}");
        let whole = run(&text, None, true).verdict();
        assert_eq!(whole, Verdict::AcceptedWithHoles, "{what}");
        let cut = run(&text, Some(FEW), true);
        let cnt = decl(&cut, "cnt");
        assert_eq!(cnt.blame(), Blame::Run, "{what}: {:#?}", cnt.errors);
        assert_eq!(decl(&cut, holed).goals.len(), 1, "{what}");
        could_not_tell(&cut);
    }
}

/// A limit's refusal of a block is reported on the block's first member, at whose name it stands, whichever member the limit was met in: here in `last`.
#[test]
fn a_limit_in_a_block_is_told_of_its_first_member() {
    let text = format!(
        "{PRE}{PX}mutual\n  other : ℕ → ℕ\n  other zero = ?\n  other (suc n) = other n\n  cnt : {{n : ℕ}} → Px n → ℕ\n  cnt {{n = zero}} p = zero\n  cnt {{n = suc n}} p = suc (cnt {{n = n}} (down n p))\n  last : ℕ → ℕ\n  last zero = let q : Id Bool (even big) true = refl in zero\n  last (suc n) = last n\n"
    );
    assert_eq!(run(&text, None, true).verdict(), Verdict::AcceptedWithHoles);
    let cut = run(&text, Some(FEW), true);
    assert_eq!(decl(&cut, "other").blame(), Blame::Run);
    for sibling in ["cnt", "last"] {
