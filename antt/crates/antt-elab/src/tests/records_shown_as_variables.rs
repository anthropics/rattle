







































































































            "t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {lets}both _ h ?\n"
            "{BIND}mk2 : {{A : Type 0}} (u : A × A) → At A u.0 × At A u.1
            "{BIND}t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {nest}\n"
            "{name}"
            ..CheckOptions::under(limits.with_max_steps(steps.min(limits.max_steps)))
            allow_holes: true,
            continue;
            goal(&c, name).ends_with(" record {a = w.a; b = w.b}"),
            panic!("an `abbrev` has its body")
            return true;
        "abbrev Each : (ℕ × ℕ → ℕ × ℕ) → Type 0
        "abbrev K : record { x : ℕ; y : ℕ } → Type 0
        "abbrev t : (w : M) (h : Heap w) → P (put _ h) → ℕ
        "At (ℕ → ℕ × ℕ) (λ x. ((r x).0, (r x).1))"
        "at-both : {A : Type 0} (a : A) → A → (F : A → Type 0) → F a → ℕ
        "bare : (w : M) (h : H w.car w.op w.one) → ℕ
        "before : (w : M) (h : Heap w) → ℕ
        "data E (n : ℕ) : Type 0 where
        "data Tg : (u : ℕ × ℕ) → Both u → Type 0 where
        "expected type `E (two (f 0) (f 1) h k 1)`, but this has type `E (two (f 0) (f 1) h k 0)`";
        "f : (A : Type 0) (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
        "infixl 6 ◌+◌
        "mod _ (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) where
        "moved : (u : M) (h : Heap u) (a b : ℕ) (e : Prim.Id ℕ a b) → P (Prim.tr ℕ a (λ _. ℕ) b e (put u h)) → ℕ
        "P (pair ((q i).0, (q i).1) (h i))"
        "P (put record {car = (f 0).car; op = (f 0).op; one = (f 0).one} h)"
        "P (put record {car = w.car; op = w.op; one = w.one} h)"
        "poly : {A : Type 0} (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
        "record Richer : Type 1 where
        "record Richer : Type 1 where
        "record WithUnit : Type 0 where
        "t : (r : ℕ × ℕ) (h : Both r) → ℕ
        "t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {units}both _ h ?\n"
        "t : (r : ℕ × ℕ) (h : Both r){} → ℕ\nt r h{} = {}{}zero\n",
        "t : (w : M) (h : Heap w) → P (put _ h)
        "to-a-constant : (f : ℕ → M) (h : Heap (f zero)) → ℕ
        "two : (r s : ℕ × ℕ) (h : At ℕ r.0 × At ℕ s.1) → ℕ
        ("call", true),
        ("field", false),
        ("nested", false),
        ("richer", true),
        ))
        ))
        ));
        );
        .collect();
        .collect();
        .expect("a line");
        .find(|e| e.name == "q")
        .map(|e| &*e.ty.as_ref().expect("a type").glued)
        .map(|i| format!("let u{i} : record {{}} = _ in "))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (each `x` hides the one before: a goal would name one in place of the record)
        1 => "bind (mkp zero) (λ p1. ".to_string(),
        _ => format!("bind (mkp p{}) (λ p{i}. ", i - 1),
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        assert!(
        assert!(decl(&c, name).steps.elaboration < 2_000, "{name}");
        assert!(steps.kernel < 1_000 && steps.elaboration < 1_000, "{name}");
        assert_eq!(decl(&c, "t").status, status, "{:?}", decl(&c, "t").errors);
        assert_eq!(holds_a_literal(&c, body), stays, "{name}");
        assert_eq!(lines_of(&large, at), (128, 0), "goal {at}");
        assert_eq!(lines_of(&small, at), (8, 0), "goal {at}");
        check(&format!(
        check(&format!(
        check_file_with(&src, options)
        decl(&c, "t").steps.elaboration
        goal(&c, "richer"),
        goal(&c, "to-a-constant"),
        goal(&c, "to-a-dimension"),
        goal(&c, "to-its-own-binder"),
        if !seen.insert(t) {
        if matches!(ts.get(t), Tm::Rec(_)) {
        let antt_terms::globals::DefBody::Checked(body) = def.body else {
        let c = check(&format!(
        let def = (c.globals.def(c.lookup_written(name).expect("admitted"))).expect("admitted");
        let lets = "let x : ℕ = pair _ h in ".repeat(blanks - 1) + "let x : ℕ = zero in ";
        let limits = antt_terms::store::Limits::on(stack);
        let nest = under_binds(16, "f _ (mk2 p16) at");
        let nest = under_binds(24, last);
        let options = CheckOptions {
        let steps = &decl(&c, name).steps;
        over(blanks, &|i| format!("let x{i} : P (pair _ h) = q0 in ")),
        over(holes, &|i| format!("let y{i} : P zero = ? in ")),
        over(hypotheses, &|i| format!(" (q{i} : P (pair r h))")),
        over(hypotheses, &|i| format!(" q{i}")),
        panic!("an `abbrev` has its body")
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
        ts.each_child(t, &mut |part| todo.push(part));
        }
        }
        };
        };
    (c.decls.iter().find(|d| d.name == name))
    (showing("P (pair r h)"), showing("P (pair (r.0, r.1) h)"))
    )
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a blank of a type with one element is solved by `record {}`, which is the record of nothing's projections)
    ] {
    admitted(&c, "back");
    admitted(&c, "t");
    admitted(&finished, "t");
    again : ℕ × ℕ → ℕ × ℕ
    again s = (s.0 , s.1)
    antt_terms::with_large_stack(move |stack| {
    assert!(!holds_a_literal(&c, def.ty) && !holds_a_literal(&c, body));
    assert!(decl(&finished, "t").steps.elaboration < 100_000);
    assert!(goal(&c, "spelled-alike").ends_with(") w"));
    assert!(goal.contains("put w h") && !goal.contains('?'), "{goal}");
    assert!(said("rich").contains(kept), "{}", said("rich"));
    assert!(said("t").contains(both), "{}", said("t"));
    assert!(sketch < finished + 100_000, "{sketch} against {finished}");
    assert!(steps < 500_000, "{steps}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    assert_eq!(decl(&c, "refused").status, Status::Rejected);
    assert_eq!(decl(&sketch, "t").status, Status::HasHoles);
    assert_eq!(entry.ty.as_ref().expect("a type").glued, "At ℕ (pair r h)");
    assert_eq!(goal(&c, "a-dimension"), "P (pair r h)");
    assert_eq!(goal(&c, "a-face"), "P (pair r h)");
    assert_eq!(goal(&c, "a-path"), "At Loop r");
    assert_eq!(goal(&c, "a-solved-blank-in-the-type"), "At (ℕ × ℕ) r");
    assert_eq!(goal(&c, "after"), "P (put w mk)");
    assert_eq!(goal(&c, "bare"), "P (put w h)");
    assert_eq!(goal(&c, "before"), "P (put w h)");
    assert_eq!(goal(&c, "folded"), "P (put w h)");
    assert_eq!(goal(&c, "nested"), "At Out r");
    assert_eq!(goal(&c, "no-name"), "At record {x : ℕ; y : ℕ} r");
    assert_eq!(goal(&c, "past-the-telescope"), "At (ℕ → ℕ × ℕ) (λ x. k)");
    assert_eq!(goal(&c, "phantom"), "At (Ph ℕ) record {n = w.n; m = w.m}");
    assert_eq!(goal(&c, "product"), "P (pair r h)");
    assert_eq!(goal(&c, "refused"), "P (put w h)");
    assert_eq!(goal(&c, "second"), "Q r");
    assert_eq!(goal(&c, "stated"), "cnt 𝓤 Hp A xs w ≡ 0");
    assert_eq!(goal(&c, "swapped"), "P (pair (r.1, r.0) h)");
    assert_eq!(goal(&c, "t"), "At (A × A) w");
    assert_eq!(goal(&c, "t"), "At (ℕ × ℕ → ℕ × ℕ) (λ x. x)");
    assert_eq!(goal(&c, "t"), "At WithUnit r");
    assert_eq!(goal(&c, "t"), "P (pair (r.0, r.1) h)");
    assert_eq!(goal(&c, "t"), "P (pair r h)");
    assert_eq!(goal(&c, "t"), "P (put w h)");
    assert_eq!(goal(&c, "the-same"), "At (Ph ℕ) w");
    assert_eq!(goal(&c, "two"), "P (pair (r.0, s.1) h)");
    assert_eq!(goal(&c, "waited"), "At (ℕ × ℕ) (u.0, u.1)");
    assert_eq!(goal(&with(256), "t"), "P (pair r h)");
    assert_eq!(goal(&with(257), "t"), "P (pair r h)");
    assert_eq!(t.goals.len(), 150);
    assert_eq!(t.status, Status::HasHoles, "{:?}", t.errors);
    binds.collect::<String>() + last + &")".repeat(n)
    check_within(text, u64::MAX)
    false
    for (name, stays) in [
    for at in 0..150 {
    for at in 0..24 {
    for name in ["in-a-signature", "in-two-clauses", "in-an-earlier-body"] {
    for name in ["same", "other"] {
    for name in ["same-shown", "other-shown"] {
    format!(
    goal.goal.as_ref().expect("a type").glued.clone()
    let (mut todo, mut seen) = (vec![t], crate::hash::Set::<TmId>::default());
    let (sketch, finished) = (steps("?", Status::HasHoles), steps("q", Status::Admitted));
    let [goal] = &decl(c, name).goals[..] else {
    let antt_terms::globals::DefBody::Checked(body) = def.body else {
    let binds = (1..=n).map(|i| match i {
    let both =
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(&format!(
    let d = c.lookup_written("t").expect("admitted");
    let d = decl(&c, "a-line");
    let d = decl(c, name);
    let def = c.globals.def(d).expect("admitted");
    let entry = (d.goals[0].context.iter())
    let finished = with("pair _ h");
    let goal = goal(&c, "t");
    let kept = "`E (pair ((f 0).0, (f 0).1) h)`";
    let large = check_within(&draft(128, 150, 128), 5_000_000);
    let lines = (decl(c, "t").goals[at].context.iter()).filter(|e| e.name.starts_with('x'));
    let over = |n: usize, each: &dyn Fn(usize) -> String| (0..n).map(each).collect::<String>();
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let showing = |ty: &str| types.iter().filter(|t| **t == ty).count();
    let sketch = with("both _ h ?");
    let small = check(&draft(8, 24, 20));
    let src = format!("{PRE}{text}");
    let steps = decl(&sketch, "t").steps.elaboration;
    let steps = |first: &str, status: Status| {
    let t = decl(&large, "t");
    let ts = c.globals.terms();
    let types: Vec<&str> = lines
    let units: String = (1..=300)
    let with = |blanks: usize| {
    let with = |last: &str| {
    while let Some(t) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    })
    });
    };
    };
    };
    };
    };
  a : ℕ
  a : ℕ
  a : ℕ
  a : ℕ
  at : At A a
  b : ℕ
  b : ℕ
  c : ℕ
  car : Type 0
  car : Type 0
  car : Type 0
  cnt (cons x xs) w = suc (cnt xs w)
  cnt : L ℕ → Both 𝓤 → ℕ
  cnt nil w = zero
  cons : A → L A → L A
  e : E n
  i : In
  in-a-signature (tg a b g) = a
  in-a-signature : Tg _ h → ℕ
  in-an-earlier-body (tg a b g) = a
  in-an-earlier-body : T w h → ℕ
  in-two-clauses (cons c cs) y = let x : Tg _ h = y in elim x [ tg a b g ↦ b ]
  in-two-clauses : L ℕ → Tg (w.0 , w.1) h → ℕ
  in-two-clauses nil y = let x : Tg _ h = y in elim x [ tg a b g ↦ a ]
  l : M
  m : ℕ
  mk : H A op one
  more : car
  more : ℕ
  n : ℕ
  nil : L A
  one : car
  one : car
  one : car
  op : car → car → car
  op : car → car → car
  op : car → car → car
  p : a ≡ a
  r : M
  rfl : Eq A a a
  suc : ℕ → ℕ
  tg : (a b : ℕ) (g : Both (a , b)) → Tg (a , b) g
  u : record {}
  where
  zero : ℕ
"
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
";
";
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A solved metavariable whose solution is the record of one variable's projections is shown as that variable (spec §5.2).
//! blank. So the blank is met through a projection, is split into its fields, and each field is solved by a projection of the variable.
//! In each text a function takes a record `u` and then something whose type names `u` through its projections alone. A call in a BODY leaves `u`
/// 24 binders. A finished text stays under 100,000 steps. With a goal, each reading and each filling in stops at the display's ceiling.
/// [`check`], under a step limit of `steps` if that is less than antt's own.
/// `last` under `n` binders `p1` … `pn`, each of the type of pairs of the one before: the type of the `n`-th, written out, has 2ⁿ⁺¹ leaves.
/// `w`'s parameter and the blank's are equal only by a computation of 10⁸ steps, or are not equal, and no field mentions them: the
/// a binder of the solution's own (`λ x. r x`, which would want Π's η as well).
/// A blank in a signature is respelled before the body is read.
/// A draft: `blanks` lines `let xᵢ : P (pair _ h) = q0`, then `holes` holes, under `hypotheses` hypotheses.
/// A field at a record type with no field is filled with `record {}`, whatever stands in the other fields. That is `r.u` by the same η.
/// A goal is recorded when its hole is met, and the solutions are judged when the task ends. The blank is solved before the hole is met, or after
/// A projection goes by the field's name. So the literal reads as the record of `w`'s projections where `w` is of a richer record type, and where it is
/// A refusal writes the record of a term's projections as the term, where its other side has the same call of that term.
/// a transparent body that a later declaration matches on.
/// A tuple that the text writes is shown as written, also where its check waited under a `let`.
/// Also in a type that mentions `Prim.tr`, which the display tidies.
/// and `w` is followed by two more.
/// Bare projections in the hypothesis's type, and an `abbrev` on both sides, which must be unfolded since it need not be injective.
/// costs as much to elaborate, so the difference is what the goal costs, with all that is judged for it.
/// declared type. It holds the types against each other as terms: `Both 𝓤` and `Both (𝓤.0, 𝓤.1)` differ. What is printed is admitted.
/// Each goal of a draft shows the variable on each line, also in a large one under a low step limit.
/// ends in a solved metavariable past the telescope. And a line of the context is filled in as the goal is.
/// However many such solutions a task has.
/// Index unification takes `w` against `(a , b)` as it takes `(w.0, w.1)`. The blank stands in a signature, in a `let` of each of two clauses, and in
/// it; or it is a second blank, which a comparison with the first one solves; or the declaration is refused after the hole.
/// Nor are the two types that are held together filled in where they could be larger than a value that is shown. The second blank's type is the type
/// Of the lines `xᵢ` of `t`'s goal number `at`: how many show the variable, and how many the record.
/// of the same record type at another parameter, which no field's type mentions. In both `w` is no element of the blank's type: its declared
/// of the sixteenth binder, 2¹⁷ leaves if written out. It is judged because the declaration has a goal, elsewhere. The same text without the goal
/// One variable, and each field its own projection.
/// Only a variable is shown for its record. An application is not, be it of a variable of the context to a constant, to a dimension, or to
/// shown as it computes.
/// so the recursive call that a fired clause leaves tells nothing of them, and the printer takes for each a variable of the context that has its
/// telescope binds: a dimension, the proof of a face.
/// texts are admitted in few steps, and a goal shows the record. Where the two are spelled alike, it shows `w`.
/// The blank's closed type is not filled in whole: that writes each entry of its telescope out once for each mention, and met the step limit at
/// The print that this was built for, in a made-up text of its shape. A function of a block takes the block's `Hp` and `A` and uses neither,
/// The record stays where the term has another type or is a call, and goes for a nested record and a field of a variable.
/// The type of `name`'s one goal, as stated.
/// The variable may be one that the solution binds itself, past the blank's telescope: a blank of a function type that was met applied.
/// The variable's declared type stands under the binders before it, and the blank's under all of them: here both mention `A`, which is bound first,
/// type and the blank's are two trees. At the same parameter they are one.
/// What goes to the kernel holds the term and not the record of its fields, in a type and in a body.
/// What is solved is filled in before the two types are held together: in the first text the blank's type is `?A × ?A`, and in the second its closed type
/// What the author defined is not what the text left to a comparison: a `where` function whose body is the record of its argument's projections is
/// Whether a record literal stands anywhere in `t`.
/// η holds at every record type: one with no name, `×`, a record of records, a record with a path for a field. And under whatever the
a-dimension : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → ℕ
a-dimension r h i = both _ h ?
a-face : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → [ i = 0 ] → ℕ
a-face r h i = [ i = 0 ↦ both _ h ? ]
a-line : (r : ℕ × ℕ) (h : Both r) → ℕ
a-line r h = let q : At ℕ (pair _ h) = at in both r h ?
a-path : (r : Loop) (h : Lp r) → ℕ
a-path r h = l _ h ?
a-solved-blank-in-the-type : (r : ℕ × ℕ) (h : At ℕ r.0 × At ℕ r.1) → ℕ
a-solved-blank-in-the-type r h = poly _ h ?
abbrev Both : ℕ × ℕ → Type 0
abbrev call : (n : ℕ) → Heap (made n) → ℕ
abbrev Each : (ℕ → ℕ × ℕ) → Type 0
abbrev field : (w : Two) → Heap w.l → ℕ
abbrev Heap : M → Type 0
abbrev K : (n : ℕ) → Ph n → Type 0
abbrev K : Ph ℕ → Type 0
abbrev Lp : Loop → Type 0
abbrev N : Out → Type 0
abbrev n10 : ℕ
abbrev nested : (w : Two) → Heap w.l → Heap w.r → ℕ
abbrev richer : (w : Richer) → H w.car w.op w.one → ℕ
abbrev T : (w : ℕ × ℕ) (h : Both w) → Type 0
abbrev W : WithUnit → Type 0
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
after : (w : M) (h : Heap w) → ℕ
after w h = last _ ? h
ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i. f (p i)
at-both _ _ _ _ = zero
back : (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) (w : Both 𝓤) (x : ℕ) (xs : L ℕ) → cnt 𝓤 Hp A xs w ≡ 0 → ℕ
back 𝓤 Hp A w x xs q = let e : cnt _ Hp A (cons x xs) w ≡ suc zero = ap suc q in zero
bare w h = first _ h ?
before w h = first _ h ?
bind : {A : Type 0} → A → (A → ℕ) → ℕ
bind a f = f a
both : (u : ℕ × ℕ) (h : Both u) → P (pair u h) → ℕ
Both u = At ℕ u.0 × At ℕ u.1
both u h p = zero
call n h = put _ h
const BIND: &str = "\
const PRE: &str = "\
data At (A : Type 0) (a : A) : Type 0 where
data Eq (A : Type 0) (a : A) : A → Type 0 where
data H (A : Type 0) (op : A → A → A) (one : A) : Type 0 where
data L (A : Type 0) : Type 0 where
data ℕ : Type 0 where
each : (u : ℕ × ℕ → ℕ × ℕ) (h : Each u) → At (ℕ × ℕ → ℕ × ℕ) u → ℕ
each : (u : ℕ → ℕ × ℕ) (h : Each u) → At (ℕ → ℕ × ℕ) u → ℕ
Each u = (n : ℕ) → At ℕ (u n).0 × At ℕ (u n).1
Each u = (p : ℕ × ℕ) → At ℕ (u p).0 × At ℕ (u p).1
each u h p = zero
each u h p = zero
f : (u : WithUnit) (h : W u) → At WithUnit u → ℕ
f : {{A : Type 0}} (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
f A u h p = zero
f u h p = zero
f u h p = zero
field w h = put _ h
first : (u : M) (h : Heap u) → P (put u h) → ℕ
first u h p = zero
fn a_blank_found_through_its_projections_is_shown_as_the_variable() {
fn a_blank_in_a_signature_is_shown_as_the_variable() {
fn a_blank_of_a_type_too_large_to_show_is_left_as_it_is() {
fn a_blank_under_many_binders_costs_no_more_than_the_displays_ceilings() {
fn a_definition_of_the_authors_is_shown_as_it_is() {
fn a_field_whose_type_has_one_element_says_nothing_against_it() {
fn a_goal_is_filled_in_with_the_variable_whenever_the_blank_was_solved() {
fn a_goal_that_is_tidied_names_no_solved_metavariable() {
fn a_match_at_a_blank_that_is_such_a_record_is_admitted() {
fn a_refusal_spells_a_record_as_its_other_side_does() {
fn a_term_stands_for_its_record_at_the_same_type_alone() {
fn a_variable_of_another_type_is_not_shown_for_the_record() {
fn a_written_tuple_whose_check_waited_under_a_let_is_shown_as_written() {
fn admitted(c: &Checked, name: &str) {
fn an_application_is_not_shown_for_the_record() {
fn an_argument_that_nothing_tells_is_found_once_the_told_one_is_the_variable() {
fn at_every_record_type_and_under_every_binder() {
fn check(text: &str) -> Checked {
fn check_within(text: &str, steps: u64) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn draft(blanks: usize, holes: usize, hypotheses: usize) -> String {
fn goal(c: &Checked, name: &str) -> String {
fn holds_a_literal(c: &Checked, t: TmId) -> bool {
fn lines_of(c: &Checked, at: usize) -> (usize, usize) {
fn many_such_solutions_are_shown_as_variables() {
fn the_goals_of_a_large_draft_show_the_variables() {
fn the_kernels_term_holds_no_record() {
fn the_two_types_and_a_goals_lines_are_filled_in() {
fn the_two_types_may_mention_an_earlier_binder() {
fn the_variable_may_be_a_binder_of_the_solution() {
fn two_types_that_only_a_long_computation_tells_apart_are_not_compared() {
fn two_variables_or_other_fields_are_no_record_of_projections() {
fn under_binds(n: usize, last: &str) -> String {
folded : (w : M) (h : Heap w) → ℕ
folded w h = first _ h ?
fst : ℕ → ℕ → ℕ
fst a b = a
Heap u = H u.car u.op u.one
infix 4 ◌≡◌
infixl 7 ◌*◌
k : (n : ℕ) (u : Ph n) → K n u → ℕ
k : (u : Ph ℕ) (h : K u) → At (Ph ℕ) u → ℕ
k : (u : record { x : ℕ; y : ℕ }) (h : K u) → At (record { x : ℕ; y : ℕ }) u → ℕ
K n u = At ℕ u.a × At ℕ u.b
k n u h = zero
K u = At ℕ u.n × At ℕ u.m
K u = At ℕ u.x × At ℕ u.y
k u h p = zero
k u h p = zero
kh : (n : ℕ) (u : Ph n) → K n u → At (Ph n) u → ℕ
kh n u h p = zero
l : (u : Loop) (h : Lp u) → At Loop u → ℕ
l u h p = zero
last : (u : M) → P (put u mk) → Heap u → ℕ
last u p h = zero
law : (u v : M) (h : Heap u) (k : Heap v) → E (two u v h k zero)
law u v h k = e
Lp u = At ℕ u.a × At (u.a ≡ u.a) u.p
made : ℕ → M
made n = record { car = ℕ; op = λ a b. a; one = n }
mk2 u = (at , at)
mkp : {A : Type 0} → A → A × A
mkp a = (a , a)
mod _ (w : ℕ × ℕ) (h : Both w) where
mod _ (w : ℕ × ℕ) (h : Both w) where
moved u h a b e p = zero
n : (u : Out) (h : N u) → At Out u → ℕ
N u = (At ℕ u.i.a × At ℕ u.i.b) × At ℕ u.c
n u h p = zero
n10 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
nested : (r : Out) (h : N r) → ℕ
nested r h = n _ h ?
nested w h k = two _ h k
no-name : (r : record { x : ℕ; y : ℕ }) (h : K r) → ℕ
no-name r h = k _ h ?
other : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
other w h = k (suc (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10))) _ h
other-shown : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
other-shown w h = kh (suc (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10))) _ h ?
P : ℕ → Type 0
P n = ℕ
pair : (u : ℕ × ℕ) → Both u → ℕ
pair u h = zero
past-the-telescope : (k : ℕ × ℕ) (h : (n : ℕ) → Both k) → ℕ
past-the-telescope k h = let u : _ = _ in let a : At (ℕ → ℕ × ℕ) u = at in let g : (n : ℕ) → Both (u n) = h in let z : ℕ → At (ℕ → ℕ × ℕ) u = λ u. ? in zero
phantom : (w : Ph (ℕ → ℕ)) (h : At ℕ w.n × At ℕ w.m) → ℕ
phantom w h = k _ h ?
poly u h p = zero
product : (r : ℕ × ℕ) (h : Both r) → ℕ
product r h = both _ h ?
put : (u : M) → Heap u → ℕ
put u h = zero
Q : ℕ × ℕ → Type 0
Q u = ℕ
record In : Type 0 where
record Loop : Type 0 where
record M : Type 1 where
record Out : Type 0 where
record Ph (A : Type 0) : Type 0 where
record Ph (n : ℕ) : Type 0 where
record Two : Type 1 where
refused : (w : M) (h : Heap w) → ℕ
refused w h = first _ h ? zero
rich : (f : ℕ → (ℕ × ℕ × ℕ)) (h : Both ((f zero).0, (f zero).1)) → E (pair ((f zero).0, (f zero).1) h) → ℕ
rich f h x = x
richer : (w : Richer) (h : H w.car w.op w.one) → ℕ
richer w h = first _ h ?
richer w h = put _ h
same : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
same w h = k (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10)) _ h
same-shown : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
same-shown w h = kh (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10)) _ h ?
second : (z : ℕ) (r : ℕ × ℕ) (h : Both r) → ℕ
second z r h = two _ _ h rfl ?
spelled-alike : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
spelled-alike w h = kh (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10) _ h ?
stated : (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) (w : Both 𝓤) (x : ℕ) (xs : L ℕ) → ℕ
stated 𝓤 Hp A w x xs = let e : cnt _ Hp A (cons x xs) w ≡ suc zero = ap suc ? in zero
suc m * n = n + (m * n)
suc m + n = suc (m + n)
swapped : (r : ℕ × ℕ) (h : At ℕ r.1 × At ℕ r.0) → ℕ
swapped r h = both _ h ?
t : (A : Type 0) (w : A × A) (n : ℕ) (h : At A w.0 × At A w.1) → ℕ
t : (f : ℕ → M) (h : Heap (f zero)) (k : Heap (f (suc zero))) → E (two (f zero) (f (suc zero)) h k (suc zero))
t : (h : (p : ℕ × ℕ) → At ℕ p.0 × At ℕ p.1) → ℕ
t : (r : WithUnit) (h : W r) → ℕ
t : (r : ℕ × ℕ) (h : Both r) (q : P (pair r h)) → ℕ
t : (w : M) (h : Heap w) (a b : ℕ) (e : Prim.Id ℕ a b) → ℕ
t A w n h = f A _ h ?
t f h k = law _ _ h k
t h = each _ h ?
t r h = both (again r) h ?
t r h = f _ h ?
t r h q = fst (both _ h {first}) ({nest})
t w h = ?
T w h = Tg _ h
t w h a b e = moved _ h a b e ?
t w h p = put _ h
the-same : (w : Ph ℕ) (h : At ℕ w.n × At ℕ w.m) → ℕ
the-same w h = k _ h ?
to-a-constant f h = first _ h ?
to-a-dimension : (r : ℕ × ℕ) (q : r ≡ r) (h : (i : 𝕀) → Both (q i)) (i : 𝕀) → ℕ
to-a-dimension r q h i = both _ (h i) ?
to-its-own-binder : (r : ℕ → ℕ × ℕ) (h : Each r) → ℕ
to-its-own-binder r h = each _ h ?
two : (u : Two) → Heap u.l → Heap u.r → ℕ
two : (u v : M) → Heap u → Heap v → ℕ → ℕ
two : (u v : ℕ × ℕ) → Both u → Eq (ℕ × ℕ) u v → Q v → ℕ
two r s h = both _ h ?
two u h k = zero
two u v h e q = zero
two u v h k n = n
unfolding cnt
unfolding cnt
unfolding ◌+◌ ◌*◌
unfolding ◌+◌ ◌*◌
unfolding ◌+◌ ◌*◌
unfolding ◌+◌ ◌*◌
unfolding ◌+◌ ◌*◌
use antt_terms::syntax::{Tm, TmId};
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
W u = At ℕ u.a
waited : ℕ × ℕ → ℕ
waited u = let z = zero in at-both (u.0, u.1) u (At (ℕ × ℕ)) ?
zero * n = zero
zero + n = n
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
}
}
}
}
}
}
}
}
◌*◌ : ℕ → ℕ → ℕ
◌+◌ : ℕ → ℕ → ℕ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
