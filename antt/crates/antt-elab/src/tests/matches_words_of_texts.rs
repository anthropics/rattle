// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of a match's refusals OVER SMALL TEXTS: that they name what the text has, that what they propose can be pasted, that what they advise can be followed, and that a refusal in a
//! `mutual` block is its own function's. (`matches_words.rs` pins every sentence on samples built by hand; no sample shows whether the data that a real text gives is right.)

use crate::session::{CheckOptions, check_file_with};

/// A refusal: the declaration that bears it, its code, what was found, and what to write.
struct Told {
    declaration: String,
    kind: String,
    /// in bytes of the text
    span: (u32, u32),
    code: &'static str,
    finding: String,
    advice: String,
    /// all of it
    words: String,
    /// the report's `expected` and `actual`
    sides: (Option<String>, Option<String>),
}

/// Every refusal of `text`, in the text's order.
fn told(text: &str) -> Vec<Told> {
    told_with(text, false)
}

/// [`told`]; `allow_holes`: as `antt check --allow-holes` checks a sketch.
fn told_with(text: &str, allow_holes: bool) -> Vec<Told> {
    let text: &'static str = Box::leak(text.to_string().into_boxed_str());
    let checked = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes,
            ..CheckOptions::on(stack)
        };
        check_file_with(text, options)
    });
    assert!(
        checked.stopped.is_none(),
        "{:?}\n{text}",
        checked.stopped.map(|e| e.words().into_owned())
    );
    let mut all = Vec::new();
    for d in &checked.decls {
        for e in &d.errors {
            all.push(Told {
                declaration: d.name.clone(),
                kind: e.kind.name(),
                span: (e.span.start, e.span.end),
                code: e.message.matter().map_or("", |m| m.code()),
                finding: e.message.finding(),
                advice: e.advice().unwrap_or_default(),
                words: e.words().into_owned(),
                sides: (e.expected(), e.actual()),
            });
        }
    }
    all
}

/// The one refusal of `text`.
fn the_refusal(text: &str) -> Told {
    let mut all = told(text);
    assert_eq!(all.len(), 1, "{}", said(&all));
    all.pop().expect("counted")
}

fn said(all: &[Told]) -> String {
    (all.iter())
        .map(|t| {
            format!(
                "in `{}` [{}]: {}; WRITE: {}\n",
                t.declaration, t.code, t.finding, t.advice
            )
        })
        .collect()
}

#[track_caller]
fn admitted(text: &str) {
    let all = told(text);
    assert!(all.is_empty(), "{}", said(&all));
}

#[track_caller]
fn holds(whole: &str, part: &str) {
    assert!(whole.contains(part), "`{part}` is not in:\n{whole}");
}

// ---------------------------------------------------------------- what is proposed can be pasted

/// The clauses that a missing case's refusal says to write, each as it is to be pasted, with `body` for a `…`.
#[track_caller]
fn clauses_to_write(advice: &str, body: &str) -> Vec<String> {
    let one = (advice.split_once("write the clause `"))
        .and_then(|(_, rest)| rest.split_once('`'))
        .map(|(clause, _)| vec![clause]);
    let several = (advice.split_once("write the clauses:\n"))
        .map(|(_, rest)| rest.lines().map(str::trim).collect::<Vec<_>>());
    (one.or(several))
        .unwrap_or_else(|| panic!("no clause to write: {advice}"))
        .into_iter()
        .map(|clause| clause.replace('…', body))
        .collect()
}

/// `text` ends with the clauses of a function that lack cases. The clauses that the refusal says to write are pasted under them, behind `indent` and with `body` for a `…`, until none is missing. Each
/// pasted clause must be read as a case that was missing: any other refusal fails the test. It gives back what was pasted, round by round.
#[track_caller]
fn pasted_until_whole(text: &str, indent: &str, body: &str) -> Vec<Vec<String>> {
    let (mut text, mut rounds) = (text.to_string(), Vec::new());
    loop {
        let all = told(&text);
        let Some(first) = all.first() else {
            return rounds;
        };
        assert_eq!(first.code, "match-missing-case", "{}\n{text}", said(&all));
        assert!(rounds.len() < 8, "it does not end:\n{text}");
        let clauses = clauses_to_write(&first.advice, body);
        for clause in &clauses {
            text += &format!("{indent}{clause}\n");
        }
        rounds.push(clauses);
    }
}

/// A function, a constructor and a field that are spelled like a part of the name of an operator in scope.
#[test]
fn a_proposed_clause_writes_what_is_spelled_like_a_part_of_an_operator_so_that_it_is_read() {
    let head = r#"data N : Type 0 where
  z : N

data D : Type 0 where
  w : D
  y : D

infixl 6 ◌x◌
◌x◌ : N → N → N
a x b = a

x : D → N
(x) y = z
"#;
    assert_eq!(pasted_until_whole(head, "", "z"), [["(x) w = z"]]);
    let con = r#"data N : Type 0 where
  z : N

data D : Type 0 where
  x : N → D
  y : D

infixl 6 ◌x◌
◌x◌ : N → N → N
a x b = a

f : D → N
f y = z
"#;
    assert_eq!(pasted_until_whole(con, "", "z"), [["f ((x) _) = z"]]);
    let field = r#"data N : Type 0 where
  z : N

data D : Type 0 where
  c : (x : N) → D
  y : D

infixl 6 ◌x◌
◌x◌ : N → N → N
a x b = a

f : D → N
f y = z
"#;
    assert_eq!(pasted_until_whole(field, "", "z"), [["f (c _) = z"]]);
}

/// A constructor that a parameter of the block around the function hides stands behind its data type; a field that is called as a constructor is gets another name.
#[test]
fn a_proposed_clause_writes_a_constructor_as_a_pattern_there_can() {
    let hidden = r#"data N : Type 0 where
  z : N

data D : Type 0 where
  c : N → D
  y : D

mod _ (c : N) where
  f : D → N
  f y = z
"#;
    assert_eq!(pasted_until_whole(hidden, "  ", "z"), [["f (D.c _) = z"]]);
    let like = r#"data Tw : Type 0 where
  nay yea : Tw

data W : Type 0 where
  mk : (nay : Tw) → Tw → W

f : W → Tw
f (mk _ yea) = yea
"#;
    assert_eq!(pasted_until_whole(like, "", "yea").len(), 1);
    // (A variable hides what is spelled like it in the patterns of its own clause: a field that is declared under the name `D` is no name to propose beside `D.c`.)
    let hides_the_path = r#"data N : Type 0 where
  z : N

data D : Type 0 where
  c : N → D
  y : D

abbrev D' : Type 0
D' = D

data W : Type 0 where
  mk : (D : N) → D' → W

mod _ (c : N) where
  f : W → N
  f (mk _ y) = z
"#;
    assert_eq!(
        pasted_until_whole(hides_the_path, "  ", "z"),
        [["f (mk _ (D.c _)) = z"]]
    );
}

/// A field that is declared under an operator's name is no name for a pattern to bind beside that operator: it is proposed as a blank.
#[test]
fn a_proposed_clause_writes_no_name_that_a_pattern_would_not_bind() {
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 6 ◌+´◌\ndata D : Type 0 where\n  c : N → D\n  ◌+´◌ : D → D → D\n\ndata E : Type 0 where\n  g : (◌+´◌+´◌ : N) → D → E\n\nf : E → N\nf (g n (c m)) = n\n";
    let rounds = pasted_until_whole(text, "", "z");
    assert!(
        rounds
            .iter()
            .flatten()
            .all(|clause| !clause.contains("◌+´◌+´◌")),
        "{rounds:?}"
    );
}

/// `{-` opens a comment.
#[test]
fn a_proposed_clause_keeps_a_brace_off_a_dash() {
    let dash = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tg (n : ℕ) : Type 0 where
  tg : Tg n

k : { -n : ℕ } → Tg -n → ℕ
k { -n = zero } t = zero
"#;
    assert_eq!(
        pasted_until_whole(dash, "", "zero"),
        [["k { -n = suc _} t = zero"]]
    );
}

/// An operator with a fixity in scope is proposed in operator form, and so are its patterns' constructors.
#[test]
fn a_proposed_clause_is_in_operator_form_where_that_is_read() {
    let text = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List : Type 0 where
  [] : List
  ◌∷◌ : ℕ → List → List

infix 4 ◌≤?◌
abbrev ◌≤?◌ : List → ℕ → ℕ
[] ≤? n = n
(x ∷ []) ≤? zero = x
"#;
    let pasted = pasted_until_whole(text, "", "zero");
    assert_eq!(pasted[0][0], "(x ∷ []) ≤? suc _ = zero", "{pasted:?}");
}

// ---------------------------------------------------------------- every missing case, each as a whole clause

const DATA: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Three : Type 0 where
  a b c : Three
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
"#;

/// [`DATA`], and then `function`.
fn with_the_data(function: &str) -> String {
    format!("{DATA}{function}")
}

const ONE: &str = r#"abbrev f : (n : ℕ) → Fin n → ℕ
f (suc n) i = n
"#;
const SEVERAL: &str = r#"abbrev g : Three → Three → ℕ
g a a = zero
"#;
const IN_A_BLOCK: &str = r#"mutual
  data Node : Type 0 where
    leaf : Three → Node
    wrap : Chain → Node
  data Chain : Type 0 where
    nil : Chain
    cons : Node → Chain → Chain
abbrev mutual
  fnode : Node → ℕ
  fnode (leaf a) = zero
  fnode (leaf b) = zero
  fnode (leaf c) = zero
  fnode (wrap x) = fchain x
  fchain : Chain → ℕ
  fchain (cons n x) = suc (fnode n)
"#;
const BENEATH_A_RECURSION: &str = r#"abbrev h : ℕ → Three → ℕ
h zero a = zero
h (suc n) a = h n a
"#;
const AT_A_PATH_CONSTRUCTOR: &str = r#"data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev k : S¹ → Three → ℕ
k base a = zero
k (loop i) a = zero
"#;
const SOME_EMPTY: &str = r#"data Vec : ℕ → Type 0 where
  vnil : Vec zero
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
abbrev look : (n : ℕ) → Vec n → Fin n → Three → ℕ
look (suc n) (vcons x v) fz a = x
look (suc n) (vcons x v) (fs i) a = look n v i a
"#;
const IN_AN_ELIM: &str = r#"abbrev p : Three → ℕ
p x = elim x [ a ↦ zero ]
"#;

/// Where an argument of the missing case has a type that no constructor fits, the clause to write is whole; pasted, it is admitted.
#[test]
fn a_missing_case_with_an_argument_of_an_empty_type_is_told_as_a_whole_clause() {
    let t = the_refusal(&with_the_data(ONE));
    holds(
        &t.finding,
        "no clause covers the case `f zero i`: no constructor fits the type of `i` there, but antt does not search a case's arguments for one of an empty type",
    );
    assert_eq!(t.advice, "write the clause `f zero i = elim i [ ]`");
    assert_eq!(
        pasted_until_whole(&with_the_data(ONE), "", "zero"),
        [["f zero i = elim i [ ]"]]
    );
}

/// Where an index is a field of an argument that the text writes whole, a declared record stays whole in the clause to write, and a tuple has blanks.
#[test]
fn a_record_that_an_equation_opened_is_proposed_so_that_it_pastes() {
    let data = "data H : ℕ → Type 0 where\n  holds : (m : ℕ) → H m\ndata G : ℕ → ℕ → Type 0 where\n  both : (m n : ℕ) → G m n\nrecord R : Type 0 where\n  x : ℕ\n  y : ℕ\ndata E : Type 0 where\nabbrev same : ℕ → ℕ\nsame n = n\n";
    for (function, clauses) in [
        (
            "f : (p : ℕ × ℕ) → H p.1 → ℕ\nf p (holds zero) = zero\n",
            &["f (_ , suc _) (holds _) = zero"][..],
        ),
        (
            "f : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\n",
            &["f p (holds (suc _)) = zero"],
        ),
        (
            "f : (p : R) → H (same p.y) → ℕ\nf p (holds zero) = zero\n",
            &["f p (holds (suc _)) = zero"],
        ),
        (
            "f : (p : R × ℕ) → H p.0.x → ℕ\nf (q , n) (holds zero) = zero\n",
            &["f (q , n) (holds (suc _)) = zero"],
        ),
        (
            "f : (p : R) → G p.x p.y → ℕ\nf _ (both zero zero) = zero\n",
            &[
                "f _ (both zero (suc _)) = zero",
                "f _ (both (suc _) _) = zero",
            ],
        ),
        (
            "f : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\nf p (holds (suc zero)) = zero\n",
            &["f p (holds (suc (suc _))) = zero"],
        ),
        // (another place has the same value, and no clause matches there)
        (
            "f : (p : R) → G zero p.y → H p.x → ℕ\nf p (both _ _) (holds (suc k)) = k\n",
            &["f p (both _ _) (holds zero) = zero"],
        ),
        // (no name marked `pattern` around a constructor that was moved)
        (
            "pattern abbrev any : (m : ℕ) → H m\nany m = holds m\nf : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\n",
            &["f p (holds (suc _)) = zero"],
        ),
        // (the body names a component)
        (
            "f : (p : ℕ × E) → H p.0 → ℕ\nf p (holds zero) = zero\n",
            &["f p (holds (suc _)) = elim p.1 [ ]"],
        ),
    ] {
        let text = format!("{NAT}{data}{function}");
        assert_eq!(
            pasted_until_whole(&text, "", "zero"),
            [clauses],
            "{function}"
        );
    }
}

/// A case of an `elim` has no place for the implicit binders that the form opens, so what the match has split there is proposed in the case's own pattern.
#[test]
fn a_case_is_proposed_without_the_implicit_binders_that_its_elim_opens() {
    let text = format!(
        "{NAT}data H : ℕ → Type 0 where\n  holds : (m : ℕ) → H m\nf : {{n : ℕ}} → H n → ℕ\nf = elim [ holds zero ↦ zero ]\n"
    );
    assert_eq!(
        the_refusal(&text).advice,
        "write the case `holds (suc _) ↦ …`"
    );
    admitted(&text.replace("↦ zero ]", "↦ zero | holds (suc _) ↦ zero ]"));
}

/// Every missing case is told at once, so that an author pastes once: also beneath a recursion, and where some of the cases have an argument of an empty type.
#[test]
fn all_the_missing_cases_are_told_at_once_and_pasted_once() {
    let t = the_refusal(&with_the_data(SEVERAL));
    holds(
        &t.finding,
        "no clause covers 4 cases, and their index equations do not rule them out",
    );
    assert_eq!(
        t.advice,
        "write the clauses:\n  g a b = …\n  g a c = …\n  g b _ = …\n  g c _ = …"
    );
    assert_eq!(
        pasted_until_whole(&with_the_data(SEVERAL), "", "zero").len(),
        1
    );
    assert_eq!(
        pasted_until_whole(&with_the_data(BENEATH_A_RECURSION), "", "zero"),
        [[
            "h zero b = zero",
            "h zero c = zero",
            "h (suc n) b = zero",
            "h (suc n) c = zero"
        ]]
    );
    let some_empty = pasted_until_whole(&with_the_data(SOME_EMPTY), "", "zero");
    assert_eq!(some_empty.len(), 1, "{some_empty:?}");
    assert_eq!(some_empty[0].len(), 5, "{some_empty:?}");
    assert!(some_empty[0][0].ends_with(" [ ]"), "{some_empty:?}");
}

/// The list does not hang on the bodies of the function's other clauses: one of them names a definition that is not admitted, in a case that stands after the first missing one. The cases after a missing
/// one are gone through with no body read. (While they were read, this text was told one clause alone, `g a _ = …`: a body that names what is not admitted is noted by `Elab::rests_on`, and the run that was
/// made for the words ended as `DependsOnUnadmitted`, so that its words were not taken.)
#[test]
fn the_missing_cases_are_listed_whatever_the_other_clauses_bodies_name() {
    let all = told(&with_the_data(
        "bad : ℕ → ℕ\nbad zero = zero\n\ng : Three → Three → ℕ\ng b a = bad zero\ng c a = zero\n",
    ));
    let g = (all.iter().find(|t| t.declaration == "g")).unwrap_or_else(|| panic!("{}", said(&all)));
    assert_eq!(g.code, "match-missing-case", "{}", g.words);
    assert_eq!(
        g.advice,
        "write the clauses:\n  g a _ = …\n  g b b = …\n  g b c = …\n  g c b = …\n  g c c = …"
    );
}

/// An `elim` with no case, and a clause whose body is one, claim that no constructor fits: EACH that does is told, to be written out.
#[test]
fn every_constructor_that_fits_is_told_at_an_elim_with_no_case() {
    let clause = the_refusal(&with_the_data("no : Three → ℕ\nno x = elim x [ ]\n"));
    assert_eq!(
        clause.code, "match-elim-with-no-cases-is-missing-a-case",
        "{}",
        clause.words
    );
    holds(
        &clause.finding,
        "this `elim … [ ]` claims that no constructor fits, and 3 cases are not ruled out by their index equations",
    );
    assert_eq!(
        clause.advice,
        "write the clauses:\n  no a = …\n  no b = …\n  no c = …"
    );
    admitted(&with_the_data(
        "no : Three → ℕ\nno a = zero\nno b = zero\nno c = zero\n",
    ));
    let form = the_refusal(&with_the_data("no : Three → ℕ\nno = λ x. elim x [ ]\n"));
    assert_eq!(
        form.advice, "write the cases:\n  a ↦ …\n  b ↦ …\n  c ↦ …",
        "{}",
        form.words
    );
    // (one that fits among those that do not)
    let one = the_refusal(&with_the_data(
        "only : Fin (suc zero) → ℕ\nonly i = elim i [ ]\n",
    ));
    holds(&one.finding, "claims that no constructor fits, and ");
}

/// Where not all are told at once, each round's clauses are still read: in a block of functions the first alone is told; at a type with a path constructor, those of one of its cases.
#[test]
fn in_a_block_and_at_a_path_constructor_the_rounds_end() {
    assert_eq!(
        pasted_until_whole(&with_the_data(IN_A_BLOCK), "  ", "zero"),
        [["fchain nil = zero"]]
    );
    let rounds = pasted_until_whole(&with_the_data(AT_A_PATH_CONSTRUCTOR), "", "zero");
    assert_eq!(
        rounds[0],
        ["k base b = zero", "k base c = zero"],
        "{rounds:?}"
    );
}

/// The cases of an `elim` expression, as they are written between its brackets.
#[test]
fn the_missing_cases_of_an_elim_are_told_as_cases() {
    let t = the_refusal(&with_the_data(IN_AN_ELIM));
    holds(&t.finding, "no case of the `elim` covers 2 cases");
    assert_eq!(t.advice, "write the cases:\n  b ↦ …\n  c ↦ …");
}

/// Under a written motive no case is ruled out, so each constructor with no case is told: as the case to paste. A field goes by its declared name only if a pattern binds that name, and once; a field
/// with no name and a dimension are blanks.
#[test]
fn the_cases_left_out_under_a_written_motive_are_told_as_cases() {
    let several = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data A : Type 0 where\n    a0 : A\n    ab : (zero : ℕ) → (n : ℕ) → (n : ℕ) → B → A\n\n  data B : Type 0 where\n    b0 : B\n    ba : A → B\n    np : (c : A) (i : 𝕀) → B [ i = 0 ↦ ba c | i = 1 ↦ ba c ]\n\na : A → ℕ\na x = elim x as (λ _. ℕ) (λ _. ℕ) [ a0 ↦ zero | ba (y → h) ↦ h ]\n",
    );
    assert_eq!(
        several.code, "match-no-case-for-a-constructor-under-a-written-motive",
        "{}",
        several.words
    );
    assert_eq!(
        several.advice,
        "write the cases:\n  ab _ n _ _ ↦ …\n  b0 ↦ …\n  np c _ ↦ …"
    );
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let one = the_refusal(&format!(
        "{data}m : ℕ → ℕ\nm x = elim x as (λ _. ℕ) [ zero ↦ zero ]\n"
    ));
    assert_eq!(one.advice, "write the case `suc _ ↦ …`");
    admitted(&format!(
        "{data}m : ℕ → ℕ\nm x = elim x as (λ _. ℕ) [ zero ↦ zero | suc _ ↦ zero ]\n"
    ));
}

/// What is sought for those words is sought in a second run of the refused declaration, and reaches no verdict: kind, code and span are what a build WITHOUT the search tells of the same texts.
/// (The spans were taken from a build of the tree as it stood before the search was written. In the block that build filed the refusal on the block's first function.)
#[test]
fn what_is_sought_for_a_missing_cases_words_moves_no_kind_code_or_span() {
    for (function, declaration, span) in [
        (ONE, "f", (249, 252)),
        (SEVERAL, "g", (246, 247)),
        (IN_A_BLOCK, "fchain", (512, 518)),
        (BENEATH_A_RECURSION, "h", (247, 248)),
        (AT_A_PATH_CONSTRUCTOR, "k", (348, 349)),
        (SOME_EMPTY, "look", (379, 382)),
        (IN_AN_ELIM, "p", (247, 248)),
    ] {
        let t = the_refusal(&with_the_data(function));
        assert_eq!(
            (&*t.declaration, &*t.kind, t.code, t.span),
            (declaration, "MissingCases", "match-missing-case", span),
            "{function}"
        );
    }
}

// ---------------------------------------------------------------- the text's own names

/// A column that the signature does not name is called as the function's other clauses call it; one that it does name, as the clauses do.
#[test]
fn a_missing_case_is_told_by_the_names_of_the_other_clauses() {
    let text = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

abbrev f : (n : ℕ) → (i : Fin n) → ℕ → ℕ
f (suc m) j zero = m
"#;
    let first = told(text).remove(0);
    assert_eq!(
        first.advice,
        "write the clauses:\n  f zero j _ = elim j [ ]\n  f (suc m) j (suc _) = …"
    );
}

/// The components of a tuple pattern, by the names that the clause in hand gives them; and no advice to "declare" what is declared nowhere.
///
/// (In this test and the three after it the equation's other side is a call of a definition that does not unfold here (`p`, `app`, `len`, `ind`: none is an `abbrev`). Under a constructor, or
/// in a call that is stuck on a variable of the match, the later variable would be left alone where it stands, and the text admitted: matches §6.3, the third left-out.)
#[test]
fn a_crossing_at_a_component_of_a_tuple_pattern_names_what_the_clause_names() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

p : ℕ → ℕ
p n = n

data Eq : ℕ → ℕ → Type 0 where
  rfl : (k : ℕ) → Eq k k

abbrev f : (n : ℕ) → (u : ℕ × ℕ) → Eq (p u.0) n → ℕ → ℕ
f n (y , z) (rfl _) zero = y
f n (y , z) (rfl _) (suc m) = f n (p y , z) (rfl _) m
"#,
    );
    assert_eq!(
        t.code,
        "match-equation-solves-a-variable-by-what-stands-after-it"
    );
    holds(&t.finding, "cannot solve the index equation `p y` = `n`");
    holds(
        &t.finding,
        "depends on `y`, which the match binds after `n` (`y` is bound in the pattern of argument 2)",
    );
    holds(&t.finding, "in the case `f n (y , z) (rfl _) ");
    assert!(!t.advice.contains("declare"), "{}", t.advice);
    holds(
        &t.advice,
        "write a variable for the pattern `rfl`, and match on that variable in a `where` function that takes `y` and then `n` as arguments",
    );
}

// ---------------------------------------------------------------- what is advised can be followed

/// An argument at a pretype cannot be declared before what its type names. What it names can be moved, if that is not what the equation solves; else a helper serves.
#[test]
fn an_equation_under_an_argument_at_a_pretype_is_mended_by_the_order_or_by_a_helper() {
    let text = |args: &str, at: &str, rest: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ng : (i : 𝕀) ({args} : ℕ) (e : Id ℕ c n) (y : ℕ [ i = 0 ↦ {at} ]) → ℕ\ng i {args} {rest}\n"
        )
    };
    let helper = "write a variable for the pattern `Prim.refl`, and match on that variable in a `where` function that takes it, the variables in its type and what depends on them, and `y` at a type that is no pretype, or not at all";
    let t = the_refusal(&text("c n", "n", "refl y = y"));
    assert_eq!(t.advice, helper);
    admitted(&text(
        "c n",
        "n",
        "e y = h c n e y\n  where\n    h : (a b : ℕ) → Id ℕ a b → ℕ → ℕ\n    h a b refl w = w",
    ));
    let t = the_refusal(&text("c n z", "z", "refl y = y"));
    assert_eq!(t.advice, format!("declare `z` before `n`, or {helper}"));
    admitted(&text("c z n", "z", "refl y = y"));
}

/// Two declared arguments, in the text's order: their order in the signature is the first remedy, and a helper that keeps the signature the second. Both are admitted.
#[test]
fn a_crossing_of_two_declared_arguments_is_mended_by_their_order_or_by_a_helper() {
    let t = the_refusal(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data L : Type 0 where
  nil : L
  cons : Nt → L → L
app : L → L → L
app nil m = m
app (cons a l) m = cons a (app l m)
data Eq {A : Type 0} (x : A) : A → Type 0 where
  refl : Eq x x
data Lift : L → L → Type 0 where
  lz : {G : L} (As : L) → Lift G (app As G)
abbrev f : {G : L} → {G' : L} → (As : L) → (x : Eq G' (app As G)) → Lift G G'
f {G = G} As refl = lz {G = G} As
"#,
    );
    assert_eq!(
        t.code,
        "match-equation-solves-a-variable-by-what-stands-after-it"
    );
    holds(
        &t.finding,
        "depends on `As`, declared after argument 2 (`G'`)",
    );
    holds(
        &t.advice,
        "declare `As` before argument 2 (`G'`), or keep the signature: write a variable for the pattern `refl`, and match on that variable in a `where` function that takes `As` and then `G'` as arguments",
    );
    admitted(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data L : Type 0 where
  nil : L
  cons : Nt → L → L
app : L → L → L
app nil m = m
app (cons a l) m = cons a (app l m)
data Eq {A : Type 0} (x : A) : A → Type 0 where
  refl : Eq x x
data Lift : L → L → Type 0 where
  lz : {G : L} (As : L) → Lift G (app As G)
abbrev f : {G : L} → (As : L) → {G' : L} → (x : Eq G' (app As G)) → Lift G G'
f {G = G} As refl = lz {G = G} As
"#,
    );
    admitted(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data L : Type 0 where
  nil : L
  cons : Nt → L → L
app : L → L → L
app nil m = m
app (cons a l) m = cons a (app l m)
data Eq {A : Type 0} (x : A) : A → Type 0 where
  refl : Eq x x
data Lift : L → L → Type 0 where
  lz : {G : L} (As : L) → Lift G (app As G)
abbrev f : {G : L} → {G' : L} → (As : L) → (x : Eq G' (app As G)) → Lift G G'
f {G = G} {G' = G'} As x = go G As G' x
  where
    go : (G : L) → (As : L) → (G' : L) → Eq G' (app As G) → Lift G G'
    go G As _ refl = lz {G = G} As
"#,
    );
}

/// The later of the two is a field of a pattern: no order of the arguments puts it first. The helper is admitted.
#[test]
fn a_crossing_at_a_field_of_a_pattern_is_mended_by_a_helper() {
    let t = the_refusal(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data L : Type 0 where
  nil : L
  cons : Nt → L → L
len : L → Nt
len nil = z
len (cons _ l) = s (len l)
data Eq (a : Nt) : Nt → Type 0 where
  refl : Eq a a
data Lk : Nt → Type 0 where
  zr : {n : Nt} (As : L) → Eq (len As) n → Lk n
abbrev f : {n : Nt} → Lk n → Nt
f (zr As refl) = z
"#,
    );
    assert_eq!(
        t.code,
        "match-equation-solves-a-variable-by-what-stands-after-it"
    );
    assert!(!t.advice.contains("declare"), "{}", t.advice);
    holds(
        &t.advice,
        "a `where` function that takes `As` and then `n` as arguments",
    );
    admitted(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data L : Type 0 where
  nil : L
  cons : Nt → L → L
len : L → Nt
len nil = z
len (cons _ l) = s (len l)
data Eq (a : Nt) : Nt → Type 0 where
  refl : Eq a a
data Lk : Nt → Type 0 where
  zr : {n : Nt} (As : L) → Eq (len As) n → Lk n
abbrev f : {n : Nt} → Lk n → Nt
f {n = n} (zr As e) = go As n e
  where
    go : (As : L) → (n : Nt) → Eq (len As) n → Nt
    go As _ refl = z
"#,
    );
}

/// The earlier of the two is a field of an earlier pattern. To declare the later argument before the argument whose pattern binds the field does NOT help (the field took the place of an implicit
/// argument that it solved), so that is not advised; the helper is admitted.
#[test]
fn a_crossing_at_a_field_of_an_earlier_pattern_is_mended_by_a_helper_and_not_by_the_order() {
    for text in [
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data Dc : Type 0 where
  induct : Nt → Dc
  axm : Nt → Dc
ind : Nt → Dc
ind n = induct n
data Ls : Type 0 where
  nl : Ls
  cs : Dc → Ls → Ls
data In (x : Dc) : Ls → Type 0 where
  here : {xs : Ls} → In x (cs x xs)
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
data Env : Ls → Type 0 where
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
abbrev g : {l : Ls} → Env l → (D : Nt) → In (ind D) l → Nt
g (decl {d = d} {ds = ds} w) D here = w
g (decl w) D (there i) = w
"#,
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data Dc : Type 0 where
  induct : Nt → Dc
  axm : Nt → Dc
ind : Nt → Dc
ind n = induct n
data Ls : Type 0 where
  nl : Ls
  cs : Dc → Ls → Ls
data In (x : Dc) : Ls → Type 0 where
  here : {xs : Ls} → In x (cs x xs)
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
data Env : Ls → Type 0 where
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
abbrev g : {l : Ls} → (D : Nt) → Env l → In (ind D) l → Nt
g D (decl {d = d} {ds = ds} w) here = w
g D (decl w) (there i) = w
"#,
    ] {
        let t = the_refusal(text);
        assert_eq!(
            t.code,
            "match-equation-solves-a-variable-by-what-stands-after-it"
        );
        assert!(!t.advice.contains("declare"), "{}", t.advice);
        holds(
            &t.advice,
            "a `where` function that takes `D` and then `d` as arguments",
        );
    }
    admitted(
        r#"data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
data Dc : Type 0 where
  induct : Nt → Dc
  axm : Nt → Dc
ind : Nt → Dc
ind n = induct n
data Ls : Type 0 where
  nl : Ls
  cs : Dc → Ls → Ls
data In (x : Dc) : Ls → Type 0 where
  here : {xs : Ls} → In x (cs x xs)
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
data Env : Ls → Type 0 where
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
abbrev g : {l : Ls} → Env l → (D : Nt) → In (ind D) l → Nt
g (decl {d = d} {ds = ds} w) D i = go D d ds i w
  where
    go : (D : Nt) → (d : Dc) → (ds : Ls) → In (ind D) (cs d ds) → Nt → Nt
    go D _ _ here w = w
    go D _ _ (there i) w = w
"#,
    );
}

/// Where the later argument's type names the earlier one, the two cannot change places as they are declared: the refusal says so, and the advice begins with the type. Here the type only spells `y`; stated
/// without it, and the two exchanged, the text is admitted.
#[test]
fn a_crossing_whose_later_argument_is_typed_over_the_earlier_says_so() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Eq (a : ℕ) : ℕ → Type 0 where\n  rfl : Eq a a\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev K : ℕ → Type 0\nK n = ℕ\n\n";
    let t = the_refusal(&format!(
        "{data}pz : (y : ℕ) → (t : K y) → Eq (double t) y → ℕ\npz y t rfl = t\n"
    ));
    assert_eq!(
        t.code, "match-equation-solves-a-variable-by-what-stands-after-it",
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "depends on `t`, declared after `y`, and whose type names `y`",
    );
    holds(
        &t.advice,
        "first state the type of `t` without `y`, if it can be; then declare `t` before `y`",
    );
    admitted(&format!(
        "{data}pz : (t : ℕ) → (y : ℕ) → Eq (double t) y → ℕ\npz t y rfl = t\n"
    ));
}

/// In a block of functions an argument at a pretype that the functions do not take alike is refused: the remedy is a module's parameter.
#[test]
fn an_argument_of_a_block_that_cannot_be_bound_again_becomes_a_modules_parameter() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let t = the_refusal(&format!(
        "{nat}mod _ (ψ : 𝔽) where\n  mutual\n    f : (φ : 𝔽) → ℕ → ℕ\n    f φ zero = zero\n    f φ (suc n) = g n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f ψ n\n"
    ));
    assert_eq!(
        t.code,
        "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype"
    );
    holds(&t.advice, "declare `φ` as a module's parameter");
    admitted(&format!(
        "{nat}mod _ (φ : 𝔽) where\n  mutual\n    f : ℕ → ℕ\n    f zero = zero\n    f (suc n) = g n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f n\n"
    ));
}

/// One of a square's two dimensions on the left: an extension type's elements bind all their dimensions at once. The refusal says so, under the code that the elaborator has for that fact; what it advises,
/// all of them or none, is admitted both ways.
#[test]
fn some_of_a_squares_dimensions_on_the_left_are_told_all_or_none() {
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nsq : ℕ → (i j : 𝕀) → ℕ [ ]\n";
    let t = the_refusal(&format!(
        "{head}sq zero i = λ j. zero\nsq (suc n) i = λ j. n\n"
    ));
    assert_eq!(
        (t.code, &*t.kind),
        ("clause-binds-too-few-dimensions", "ExpectedFunctionType"),
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "each clause writes 1 of the 2 dimension patterns",
    );
    holds(
        &t.advice,
        "write all 2 dimension patterns, or none and bind the dimensions on the right",
    );
    admitted(&format!("{head}sq zero i j = zero\nsq (suc n) i j = n\n"));
    admitted(&format!(
        "{head}sq zero = λ i j. zero\nsq (suc n) = λ i j. n\n"
    ));
}

/// A pattern at a type that is only SEALED: definitions are abstract by default, so an author meets this often. The refusal names the definition that the type is stuck on and says to unfold it, and
/// does not advise another order of the matches; with the line written the text is admitted (`tests::unfolding_help` holds the line that antt tries).
#[test]
fn a_pattern_at_a_type_that_is_only_sealed_is_told_what_to_unfold() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nNat : Type 0\nNat = ℕ\n\nTwo : Type 0\nTwo = ℕ × ℕ\n\nFun : Type 0\nFun = ℕ → ℕ\n\n";
    for (code, on, signature, clauses) in [
        (
            "match-on-no-data-type",
            "Nat",
            "pred : Nat → ℕ",
            "pred zero = zero\npred (suc n) = n",
        ),
        (
            "match-tuple-pattern-at-no-record",
            "Two",
            "fst : Two → ℕ",
            "fst (a , b) = a",
        ),
        (
            "pattern-at-no-function-type",
            "Fun",
            "more : ℕ → Fun",
            "more zero b = b\nmore (suc a) b = a",
        ),
        (
            "match-goal-is-no-function",
            "Fun",
            "bare : Fun",
            "bare = elim [ zero ↦ zero | suc n ↦ n ]",
        ),
    ] {
        let t = the_refusal(&format!("{data}{signature}\n{clauses}\n"));
        assert_eq!(t.code, code, "{}", t.words);
        holds(&t.words, &format!("{on}`, which does not unfold here"));
        assert!(
            !t.words.contains("match first on the argument"),
            "{}",
            t.words
        );
        admitted(&format!("{data}{signature}\nunfolding {on}\n{clauses}\n"));
    }
}

/// An implicit argument that a clause names twice, and one that the signature has not, are told as they are of a clause whose patterns are all names.
#[test]
fn an_implicit_that_a_clause_names_twice_is_told_so() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let twice = the_refusal(&format!(
        "{data}f : {{A : Type 0}} → A → ℕ → A\nf {{A}} a {{A = B}} zero = a\nf {{A}} a {{A = B}} (suc n) = a\n"
    ));
    assert_eq!(twice.code, "implicit-named-again", "{}", twice.words);
    holds(
        &twice.words,
        "a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}` before its next explicit argument",
    );
    // (so too of a constructor's implicit field)
    let field = the_refusal(&format!(
        "{data}data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {{n : ℕ}} → ℕ → Vec n → Vec (suc n)\n\nh : {{k : ℕ}} → Vec k → ℕ\nh nil = zero\nh (cons {{n}} {{n = m}} x xs) = m\n"
    ));
    assert_eq!(field.code, "implicit-named-again", "{}", field.words);
    holds(
        &field.words,
        "a pattern before this one already names `cons`'s implicit `{n}`, and `cons` has no further `{n}`",
    );
    assert!(
        !field.words.contains("has no implicit field called"),
        "{}",
        field.words
    );
    let none = the_refusal(&format!(
        "{data}g : {{A : Type 0}} → A → ℕ → A\ng {{C = B}} a zero = a\ng {{C = B}} a (suc n) = a\n"
    ));
    assert_eq!(none.code, "pattern-names-no-implicit", "{}", none.words);
    holds(
        &none.words,
        "the signature has no implicit `C` at this position",
    );
}

/// Where a match waits for something that is left open, the advice is the edit that decides THAT: a hole is filled, an implicit argument given by its name, and of a term that waits for its type what
/// is written out is what the term waits for, the term itself being written already.
#[test]
fn a_match_that_waits_says_what_decides_what_it_waits_for() {
    let hole = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev h5 : (m : ℕ) → Vec ℕ ? → ℕ
h5 m vnil = zero
h5 m (vcons y ys) = y
"#,
    );
    assert_eq!(
        hole.code, "match-needs-what-is-still-open",
        "{}",
        hole.words
    );
    holds(&hole.advice, "fill the hole at ");
    let implicit = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data AtN : ℕ → Type 0 where
  hereN : (v : ℕ) → AtN v

abbrev mkN : {v : ℕ} → AtN v
mkN {v} = hereN v

abbrev k : ℕ
k = let a = mkN in elim a [ hereN v ↦ zero ]
"#,
    );
    assert_eq!(
        implicit.code, "match-needs-what-is-still-open",
        "{}",
        implicit.words
    );
    holds(&implicit.advice, "{v = …}");
    for t in [&hole, &implicit] {
        assert!(
            !t.words.contains("write the type or the argument that"),
            "{}",
            t.words
        );
    }
}

/// A face's refusal stands at the FIRST clause of the path constructor's case. Where a later argument is matched beneath the cube, the clause that gives the value is another: the sentence and the advice
/// say which by its left-hand side.
#[test]
fn a_face_that_is_not_met_is_told_of_the_case_that_gives_the_value() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev w : ℕ → S¹ → ℕ
w zero s = zero
w (suc x) base = zero
w (suc zero) (loop i) = zero
w (suc (suc n)) (loop i) = w n (loop i)
"#,
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.finding,
        "on the face `i = 0` the case `w (suc (suc n)) (loop i)` gives ",
    );
    holds(
        &t.advice,
        "make the case `w (suc (suc n)) (loop i)` compute to the wanted value on the face `i = 0`",
    );
    // (Where a value shows the record of the recursion's hypotheses, nobody is told to name it on the left: no text can.)
    if t.finding.contains("`H ") {
        holds(
            &t.words,
            "(`H` holds what the recursion gives at the smaller parts of its argument",
        );
    }
    assert!(!t.words.contains("name it there first"), "{}", t.words);
}

/// An `elim n [ … ]` with no motive leaves the type that is expected as it is in every case (12.3). Where that type names `n`, a mismatch in a case's body is told with an aside that says so and what to write;
/// both remedies are admitted. The refusal itself is as it was; and where the type does not name `n`, nothing is added.
#[test]
fn a_mismatch_in_a_case_whose_goal_names_what_is_matched_on_says_so() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Opt (A : Type 0) : Type 0 where\n  none : Opt A\n  some : A → Opt A\ndata Eq (a : ℕ) : ℕ → Type 0 where\n  refl : Eq a a\n\n";
    let signature = "is-zero : (n : ℕ) → Opt (Eq n zero)\n";
    let t = the_refusal(&format!(
        "{data}{signature}is-zero n = elim n [ zero ↦ some refl | suc m ↦ none ]\n"
    ));
    assert_eq!(t.kind, "TypeMismatch", "{}", t.words);
    holds(&t.words, "this `refl` lands at index `n`");
    holds(
        &t.words,
        "(The type that is expected here names `n`, which this `elim n [ … ]` matches on. With no motive that type stays as it is in every case: `n` is not replaced by the case's constructor. Write the motive, `elim n as (λ k. …) [ … ]`, or match on `n` by clauses.)",
    );
    admitted(&format!(
        "{data}{signature}is-zero n = elim n as (λ k. Opt (Eq k zero)) [ zero ↦ some refl | suc m ↦ none ]\n"
    ));
    admitted(&format!(
        "{data}{signature}is-zero zero = some refl\nis-zero (suc m) = none\n"
    ));
    // (so too after a refusal of another kind: a constructor of another type, here; not after a name that nothing binds)
    let other = the_refusal(&format!(
        "{data}{signature}is-zero n = elim n [ zero ↦ zero | suc m ↦ none ]\n"
    ));
    assert_ne!(other.kind, "TypeMismatch", "{}", other.words);
    holds(
        &other.words,
        "(The type that is expected here names `n`, which this `elim n [ … ]` matches on.",
    );
    let unbound = the_refusal(&format!(
        "{data}{signature}is-zero n = elim n [ zero ↦ nowhere | suc m ↦ none ]\n"
    ));
    assert_eq!(unbound.kind, "Scope", "{}", unbound.words);
    assert!(
        !unbound.words.contains("With no motive"),
        "{}",
        unbound.words
    );
    let slip = the_refusal(&format!(
        "{data}slip : ℕ → Opt ℕ → Opt ℕ\nslip n o = elim n [ zero ↦ some o | suc m ↦ o ]\n"
    ));
    assert_eq!(slip.kind, "TypeMismatch", "{}", slip.words);
    assert!(!slip.words.contains("With no motive"), "{}", slip.words);
}

/// A motive that leaves out the indices of the scrutinee's type is told what a motive binds, and the remedy is admitted.
#[test]
fn a_motive_that_is_short_of_an_index_is_told_what_a_motive_binds() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Fin : ℕ → Type 0 where\n  fz : (n : ℕ) → Fin (suc n)\ndata Le : ℕ → ℕ → Type 0 where\n  le : (n : ℕ) → Le n n\n\n";
    let fin = |motive: &str| {
        format!("{data}f : (n : ℕ) → Fin n → ℕ\nf n x = elim x as ({motive}) [ fz k ↦ k ]\n")
    };
    let le = |motive: &str| {
        format!("{data}f : (n : ℕ) → Le n n → ℕ\nf n x = elim x as ({motive}) [ le k ↦ k ]\n")
    };
    for (short, aside, whole) in [
        (
            fin("λ y. ℕ"),
            "has 1 index. A motive binds the indices first, then the value: `as (λ i x. …)`.)",
            fin("λ i x. ℕ"),
        ),
        (fin("λ y. Id (Fin n) y y"), "has 1 index.", fin("λ i x. ℕ")),
        (
            le("λ j. λ y. ℕ"),
            "has 2 indices. A motive binds the indices first, then the value: `as (λ i1 i2 x. …)`.)",
            le("λ i1 i2 x. ℕ"),
        ),
    ] {
        let t = the_refusal(&short);
        assert_eq!(t.kind, "TypeMismatch", "{}", t.words);
        holds(&t.words, aside);
        admitted(&whole);
    }
    for other in [
        "λ i y. n",
        "λ y. nowhere",
        "λ i. elim i [ zero ↦ λ y. n | suc m ↦ λ y. ℕ ]",
    ] {
        let slip = the_refusal(&fin(other));
        assert!(!slip.words.contains("A motive binds"), "{}", slip.words);
    }
}

/// Where the place at which no exact split is lies within an argument's pattern, it is said so: the function has one argument, and no "argument 2".
#[test]
fn a_place_within_a_pattern_is_not_called_an_argument() {
    let t = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nfirst : ℕ × ℕ → ℕ\nfirst (zero , n) = n\nfirst ((a , b) , n) = a\n",
    );
    assert_eq!(t.code, "match-not-exact-split", "{}", t.words);
    holds(
        &t.finding,
        "at component 1 of the tuple at argument 1 clause 1 has a constructor and clause 2 has a tuple or a record's pattern",
    );
    holds(
        &t.advice,
        "write the kind of pattern that the type at component 1 of the tuple at argument 1 takes",
    );
}

/// An `unfold … in` around a recursive call: the refusal names the call's result among what it speaks of, and what it advises is admitted.
#[test]
fn an_unfold_in_around_a_recursive_call_is_told_to_hand_the_result_in() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nr : ℕ → ℕ\nr zero = zero\n";
    let t = the_refusal(&format!("{data}r (suc n) = unfold ◌+◌ in (zero + r n)\n"));
    assert_eq!(t.kind, "NotYetSupported", "{}", t.words);
    holds(&t.words, "the result of a recursive call");
    admitted(&format!(
        "{data}r (suc n) = go (r n)\n  where\n    go : ℕ → ℕ\n    go k = unfold ◌+◌ in (zero + k)\n"
    ));
}

/// A clause whose body is `elim b [ ]` at a type that is no data type there is refused at the `elim`; the `unfolding` line is admitted where the refusal says, in a `mutual` block too.
#[test]
fn an_elim_of_no_case_at_no_data_type_is_refused_at_the_elim() {
    let data = format!("{NAT}Shut : Type 0\nShut = ⊥\n");
    for (before, after) in [
        ("c : Shut → ℕ\n", "c b = elim b [ ]\n"),
        (
            "c : ℕ → Shut → ℕ\n",
            "c zero b = zero\nc (suc n) b = elim b [ ]\n",
        ),
        (
            "mutual\n  ",
            "c : ℕ → Shut → ℕ\n  c zero b = elim b [ ]\n  c (suc n) b = d n\n  d : ℕ → ℕ\n  d zero = zero\n  d (suc n) = d n\n",
        ),
    ] {
        let text = format!("{data}{before}{after}");
        let t = the_refusal(&text);
        assert_eq!(t.code, "match-on-no-data-type", "{}", t.words);
        assert!(text[t.span.0 as usize..].starts_with("elim b"), "{text}");
        holds(
            &t.words,
            "on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; ",
        );
        let (_, indent) = before.rsplit_once('\n').expect("a line ends");
        admitted(&format!("{data}{before}unfolding Shut\n{indent}{after}"));
    }
    let text = format!("{NAT}c : (ℕ → ℕ) → ℕ\nc b = elim b [ ]\n");
    let t = the_refusal(&text);
    assert!(text[t.span.0 as usize..].starts_with("elim b"), "{text}");
}

/// Beneath a path constructor's split the calls are read against deep patterns. Under an overloaded name that does not double with each level: no step limit would end it.
#[test]
fn deep_patterns_under_an_overloaded_name_are_read_once_beneath_a_path_constructor() {
    let sucs = |k: usize, x: &str| format!("{}{x}{}", "(suc ".repeat(k), ")".repeat(k));
    let mut text = format!(
        "{NAT}data Od : Type 0 where\n  suc : Od → Od\ndata H : Type 0 where\n  pt : ℕ → H\n  seg : (n : ℕ) (i : 𝕀) → H [ i = 0 ↦ pt n | i = 1 ↦ pt n ]\nmutual\n  data T : Type 0 where\n    t0 : T\n    t1 : T → T\n  data U : Type 0 where\n    u : T → U\nf : H → T → ℕ\n"
    );
    for k in 0..30 {
        let small = sucs(k, "zero");
        text += &format!("f (pt {small}) t = zero\nf (seg {small} i) t = zero\n");
    }
    let n = sucs(30, "n");
    for h in [format!("(pt {n})"), format!("(seg {n} i)")] {
        text += &format!("f {h} t0 = zero\nf {h} (t1 t) = f {h} t\n");
    }
    admitted(&text);
}

/// A pattern on a field that the index equations make one with an earlier argument is a match on that argument. The call's text does descend there, and the refusal does not deny it; what it advises is
/// admitted.
#[test]
fn a_call_that_descends_where_the_equations_have_decided_is_told_where_to_write_the_pattern() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\ndata S : (n : ℕ) → Vec n → Type 0 where\n  mk : {n : ℕ} → (v : Vec n) → S n v\n\ng : (n : ℕ) → (w : Vec n) → S n w → ℕ\n";
    let t = the_refusal(&format!(
        "{data}g n w (mk nil) = zero\ng n w (mk (cons {{n = k}} x xs)) = suc (g k xs (mk xs))\n"
    ));
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    assert!(
        !t.finding
            .contains("at no argument is what it passes a proper part"),
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "What it passes at field 1 of `mk` at argument 3 is a proper part of the pattern there; but the index equations decide what stands there, so that pattern is a match on another argument, argument 2",
    );
    holds(
        &t.advice,
        "write the pattern that stands at field 1 of `mk` at argument 3 at argument 2 as well",
    );
    admitted(&format!(
        "{data}g n nil (mk nil) = zero\ng n (cons {{n = k}} x xs) (mk (cons y ys)) = suc (g k xs (mk xs))\n"
    ));
}

/// A call leaves out the implicit argument on which the function recurses, and nothing forces it: the advice shows what to write, and with it the text is admitted.
#[test]
fn a_call_that_leaves_out_the_implicit_argument_that_gets_smaller_is_told_what_to_write() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nign : {k : ℕ} → P k → ℕ\nign q = zero\n\nrep : {n : ℕ} → P n\nrep {n = zero} = p zero\nrep {n = suc n} = let u = ign ";
    let t = the_refusal(&format!("{data}rep in p (suc n)\n"));
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    holds(
        &t.advice,
        "write the implicit argument that gets smaller at the call, set to a part of its pattern: `rep {n = …}`",
    );
    admitted(&format!("{data}(rep {{n = n}}) in p (suc n)\n"));
}

/// A function whose whole body is `elim [ … ]` has no pattern of its own: a call of itself in a case is told so, and is not told to write "the pattern's own variable", which it does. Both remedies
/// are admitted.
#[test]
fn a_function_whose_body_is_an_elim_calls_itself_through_a_named_hypothesis() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndouble : ℕ → ℕ\n";
    let t = the_refusal(&format!(
        "{data}double = elim [ zero ↦ zero | suc n ↦ suc (suc (double n)) ]\n"
    ));
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    holds(&t.finding, "the function's clause writes no pattern");
    holds(
        &t.advice,
        "write the function by clauses that match on the argument that gets smaller; or, if its body is an `elim [ … ]`, name the hypothesis in the case, `(r → h)`, and write `h` for the call",
    );
    admitted(&format!(
        "{data}double = elim [ zero ↦ zero | suc (n → h) ↦ suc (suc h) ]\n"
    ));
    admitted(&format!(
        "{data}double zero = zero\ndouble (suc n) = suc (suc (double n))\n"
    ));
    // (no `elim` stands in this body, and none is spoken of but under an "if")
    let plain = the_refusal(&format!("{data}double = λ n. double n\n"));
    if plain.code == "match-not-structural" {
        holds(&plain.finding, "the function's clause writes no pattern");
        assert!(!plain.finding.contains("elim"), "{}", plain.words);
    }
}

/// Where a value holds a hypothesis of the recursion, the refusal shows the recursive call on the field. Nobody is told to name it.
#[test]
fn a_hypothesis_in_a_faces_refusal_is_shown_as_the_recursive_call() {
    let t = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata T : Type 0 where\n  leaf : T\n  node : T → T\n  tp : (t : T) (i : 𝕀) → T [ i = 0 ↦ node t | i = 1 ↦ leaf ]\n\ng : T → ℕ\ng leaf = zero\ng (node t) = g t\ng (tp t i) = zero\n",
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.finding,
        "on the face `i = 0` the case `g (tp t i)` gives `0`, where `g t` is wanted",
    );
    assert!(!t.words.contains("name it there first"), "{}", t.words);
}

/// A path constructor's case that is matched at a fixed index carries the proofs of its index equations, and what is compared at its faces is printed as that machinery. The refusal also says what the two are
/// with those proofs put to `refl`, in the clause's own variables.
#[test]
fn a_faces_refusal_under_index_equations_says_the_two_in_plain_terms() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev pW : D false → ℕ
pW (df n) = suc n
pW (dl n i) = suc n

abbrev p : D false → ℕ
p (df n) = suc n
p (dl n i) = n
"#,
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.finding,
        "In plain terms: on that face what is written computes to `n`, and there it must be `suc n` (both taken with this match's index equations proved by `refl`)",
    );
    // (they are two values, told in the order of the sentence: what is found, then what is required)
    holds(
        &t.words,
        "as printed, the two values differ only where one has `n` (found)",
    );
    assert!(!t.words.contains("the two types"), "{}", t.words);
    // (the proof on which the two as quoted are stuck is said to be one, and nobody is told to name it)
    holds(
        &t.finding,
        "is the proof of an index equation of this match)",
    );
    assert!(!t.words.contains("name it there first"), "{}", t.words);
}

/// At a fixed index the equations bind a recursive field and its hypothesis again; a face's refusal still shows the call, and in an `elim` the field by its name.
#[test]
fn a_faces_refusal_at_a_fixed_index_shows_the_recursive_call() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata T : ℕ → Type 0 where\n  a : (n : ℕ) → T n\n  w : (n : ℕ) → T n → T n\n  p : (n : ℕ) (x : T n) (i : 𝕀) → T n [ i = 0 ↦ w n x | i = 1 ↦ x ]\n\nf : T zero → ℕ\n";
    let t = the_refusal(&format!(
        "{data}f (a k) = k\nf (w k x) = suc (f x)\nf (p k x i) = suc (f x)\n"
    ));
    holds(&t.words, "gives `suc (f x)`, where `f x` is wanted");
    let t = the_refusal(&format!(
        "{data}f t = elim t [ a k ↦ k | w k (x → h) ↦ suc h | p k (x → h) i ↦ suc h ]\n"
    ));
    holds(&t.words, "is the induction hypothesis of `x`");
    assert!(!t.words.contains("is not in scope here"), "{}", t.words);
}

/// Where a face shows a dimension that the clause writes as `_`, the refusal says where the text binds it, and to write a name there. A dimension is never implicit: `{name = …}` is not advised. With
/// the dimension named nothing of the kind is said.
#[test]
fn a_face_that_shows_a_dimension_which_the_clause_writes_as_a_blank_says_where() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\np : S¹ → ℕ → ℕ\np base n = n\n";
    let t = the_refusal(&format!("{data}p (loop _) i = suc i\n"));
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.words,
        "the text binds it as `_`, at 10:9; write a name there first",
    );
    assert!(!t.words.contains("{name = …}"), "{}", t.words);
    // (nor of a dimension that a case of an `elim` expression writes)
    let in_an_elim = the_refusal(&format!(
        "{data}p (loop j) n = n\n\nq : ℕ → S¹ → ℕ\nq = elim [ zero ↦ λ _. zero | suc (n → hn) ↦ elim [ base ↦ hn base | loop i ↦ suc zero ] ]\n"
    ));
    assert_eq!(
        in_an_elim.code, "match-face-not-met",
        "{}",
        in_an_elim.words
    );
    assert!(
        !in_an_elim.words.contains("`i` is not in scope here"),
        "{}",
        in_an_elim.words
    );
    let named = the_refusal(&format!("{data}p (loop j) i = suc i\n"));
    holds(
        &named.finding,
        "on the face `j = 0` the case `p (loop j) i` gives `suc i`, where `i` is wanted",
    );
    assert!(
        !named.words.contains("not in scope here"),
        "{}",
        named.words
    );
}

/// Only a value whose every form is known to print as it is written is said in plain terms without a remark: of any other the sentence says that the notation is antt's.
#[test]
fn the_plain_sentence_remarks_on_a_value_that_is_not_vouched_for_as_source() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata D : Bool → Type 0 where\n  dt : D true\n  df : ℕ → D false\n  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]\nabbrev idf : {A : Type 0} → A → A\nidf a = a\n\n";
    let remark = "proved by `refl`; the value is in the notation antt prints, which is not always source syntax)";
    // (an item with an implicit argument, which is left out of the print; a tuple)
    let implicit = the_refusal(&format!(
        "{data}f : (ℕ → ℕ) → D false → ℕ\nf g (df n) = idf (g n)\nf g (dl n i) = n\n"
    ));
    holds(&implicit.finding, remark);
    let tuple = the_refusal(&format!(
        "{data}t : D false → ℕ × ℕ\nt (df n) = (n , n)\nt (dl n i) = (n , zero)\n"
    ));
    holds(&tuple.finding, remark);
    // (a bound variable takes no implicit argument: applied, it prints as it is written)
    let variable = the_refusal(&format!(
        "{data}v : (ℕ → ℕ) → D false → ℕ\nv g (df n) = g n\nv g (dl n i) = n\n"
    ));
    holds(
        &variable.finding,
        "there it must be `g n` (both taken with this match's index equations proved by `refl`)",
    );
}

/// A face's refusal of a function by clauses stands at the BODY of the clause that makes the case, where one clause does: there its variables are in scope, and a hole shows the goal. Beneath a later
/// EARLIER argument's match that is the clause of the case in the sentence, and not the first clause of the path constructor's. Where several clauses make the case, the refusal stands where the compiler
/// put it.
#[test]
fn a_faces_refusal_stands_at_the_body_of_the_clause_that_makes_the_case() {
    let at = |text: &str| {
        let t = the_refusal(text);
        assert_eq!(t.code, "match-face-not-met", "{}", t.words);
        text[t.span.0 as usize..t.span.1 as usize].to_string()
    };
    assert_eq!(
        at(r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev pW : D false → ℕ
pW (df n) = suc n
pW (dl n i) = suc n

abbrev p : D false → ℕ
p (df n) = suc n
p (dl n i) = n
"#),
        "n"
    );
    // (the case is `w (suc (suc n)) (loop i)`, the fourth clause's; the first clause for `loop` is the third)
    assert_eq!(
        at(r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev w : ℕ → S¹ → ℕ
w zero s = zero
w (suc x) base = zero
w (suc zero) (loop i) = zero
w (suc (suc n)) (loop i) = w n (loop i)
"#),
        // (an application's span ends with its last argument's, which has no parenthesis of its own: so for every refusal that stands at such a term)
        "w n (loop i"
    );
    // (Matched AFTER the path constructor, the second argument is split beneath the cube: the case that is held to its faces is `f (loop i) _`, which two clauses make. It has no one body: the refusal stands
    // where the compiler put it, at the first of them, whole.)
    let later = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nf : S¹ → ℕ → ℕ\nf base zero = zero\nf base (suc n) = zero\nf (loop i) zero = zero\nf (loop i) (suc n) = suc (suc zero)\n";
    assert_eq!(at(later), "f (loop i) zero = zero");
}

/// All of one message goes by one naming: the face, the case and the values call the dimension as the author does, also where the cube has been bound again since the label was made.
#[test]
fn a_faces_refusal_calls_the_dimension_as_the_author_does() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data D : Type 0 where
  d0 d1 : D
  dl : (x : Fin (suc (suc zero))) (i : 𝕀) → D [ i = 0 ↦ d0 | i = 1 ↦ d0 ]
data P : Type 0 where
  p0 p1 : P
  pp : (i : 𝕀) → P [ i = 0 ↦ p0 | i = 1 ↦ p0 ]
  pq : (i : 𝕀) → P [ i = 0 ↦ p0 | i = 1 ↦ p1 ]
abbrev g2 : D → P
g2 d0 = p0
g2 d1 = p1
g2 (dl fz i) = pp i
g2 (dl (fs fz) i) = pq i
"#,
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(&t.finding, "on the face `i = 1` the case `g2 (dl (fs ");
    holds(&t.finding, ") i)` gives ");
}

/// Under a written motive a case's label holds the constructor's fields and not the constructor: the case is said as the text writes it.
#[test]
fn a_case_under_a_written_motive_is_said_under_its_constructor() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
data IB : ℕ → Type 0 where
  ibz : IB zero
  ibs : (n : ℕ) (b : Bool) → IB (suc n)
  ibp : (n : ℕ) (b : Bool) (i : 𝕀) → IB (suc n) [ i = 0 ↦ ibs n b | i = 1 ↦ ibs n b ]
abbrev w4 : (n : ℕ) → IB n → J
w4 n x = elim x as (λ _ _. J) [ ibz ↦ ja | ibs m b ↦ ja | ibp m true i ↦ jp i | ibp m false i ↦ ja ]
"#,
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(&t.finding, "on the face `i = 1` the case `ibp ");
    holds(&t.finding, " true i` gives `jb`, where `ja` is wanted");
}

// ---------------------------------------------------------------- whose a refusal is

/// A refusal that lies in one member's clause is that member's, also where it is made after every body is read; and the clause's names are in scope there.
#[test]
fn a_refusal_in_a_mutual_block_is_filed_on_the_function_in_whose_clause_it_lies() {
    let t = the_refusal(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
mutual
  data XA : Type 0 where
    a0 : ℕ → XA
    ap : (k : ℕ) (i : 𝕀) → XA [ i = 0 ↦ a0 k | i = 1 ↦ a0 k ]
  data XB : Type 0 where
    b0 : XA → XB
    bq : (k : ℕ) (i j : 𝕀) → XB [ i = 0 ↦ b0 (ap k j) | i = 1 ↦ b0 (ap k j) | j = 0 ↦ b0 (a0 k) | j = 1 ↦ b0 (a0 k) ]
  data XC : Type 0 where
    c0 : XB → XC
    cp : (k : ℕ) (i : 𝕀) → XC [ i = 0 ↦ c0 (bq k i i) | i = 1 ↦ c0 (b0 (a0 k)) ]
abbrev mutual
  hb : XB → ℕ
  hb (b0 x) = ha x
  hb (bq k i j) = k
  hc : XC → ℕ
  hc (c0 y) = hb y
  hc (cp k i) = suc k
  ha : XA → ℕ
  ha (a0 k) = k
  ha (ap k i) = k
"#,
    );
    assert_eq!((&*t.declaration, t.code), ("hc", "match-face-not-met"));
    holds(&t.finding, "` gives `suc k`, where `k` is wanted");
    assert!(!t.finding.contains("not in scope"), "{}", t.finding);
}

/// A pattern that does not fit the type of its argument is refused in a `mutual` block as in a function on its own: under the same code, at the pattern, in its function. The block may go by
/// the eliminators or by a memo, on one type or on two, and the slip may stand beside all the cases or in place of one.
#[test]
fn a_slip_in_a_pattern_is_told_in_a_mutual_block_as_in_a_lone_function() {
    let others = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata W : Type 0 where\n  w0 : W\n  ws : W → W\n  wn : ℕ → W\npattern abbrev none : W\nnone = w0\n";
    let sorts = "mutual\n  data T : Type 0 where\n    t0 : T\n    ts : U → T\n  data U : Type 0 where\n    u0 : U\n    us : T → U\n";
    let circle =
        "  data C : Type 0 where\n    pt : C\n    lp : (i : 𝕀) → C [ i = 0 ↦ pt | i = 1 ↦ pt ]\n";
    let vectors = "data V : ℕ → Type 0 where\n  v0 : V zero\n  vs : {k : ℕ} → V k → V (suc k)\n";
    let with_a_circle = format!("{sorts}{circle}");
    // the declarations; then for `g`, and for `f`, the type and its two constructors
    let types = [
        ("", ["ℕ", "zero", "suc"], ["ℕ", "zero", "suc"]),
        (sorts, ["T", "t0", "ts"], ["U", "u0", "us"]),
        (&*with_a_circle, ["T", "t0", "ts"], ["U", "u0", "us"]),
        (vectors, ["V k", "v0", "vs"], ["V k", "v0", "vs"]),
    ];
    for (data, [ty, base, step], [its_ty, its_base, its_step]) in types {
        let index = if ty == "V k" { "{k : ℕ} → " } else { "" };
        let (too_many, unknown) = (format!("{step} n m"), format!("{step} {{no = m}} n"));
        let slips = ["w0", "ws n", "wn n", "none", step, &too_many, &unknown];
        for (slip, in_place_of_a_case) in slips.iter().flat_map(|s| [(s, false), (s, true)]) {
            let g = |indent: &str, call: &str| {
                let body = if slip.contains(" n") { call } else { "zero" };
                let first = format!("{indent}g a {base} = a\n");
                let first = if in_place_of_a_case { "" } else { &first };
                format!(
                    "{indent}g : {index}ℕ → {ty} → ℕ\n{first}{indent}g a ({slip}) = {body}\n{indent}g a ({step} n) = {call}\n"
                )
            };
            let lone = the_refusal(&format!("{others}{data}{}", g("", "zero")));
            let block = format!(
                "{others}{data}mutual\n  f : {index}ℕ → {its_ty} → ℕ\n  f a {its_base} = a\n  f a ({its_step} n) = g a n\n{}",
                g("  ", "f a n")
            );
            let t = the_refusal(&block);
            assert_eq!((&*t.declaration, t.code), ("g", lone.code), "{block}");
            let pattern = block.find(&format!("({slip})")).expect("it is there") as u32;
            let within = pattern < t.span.0 && t.span.1 <= pattern + 1 + slip.len() as u32;
            assert!(within, "{block}\n{}", t.words);
        }
    }
}

/// A call that changes a field which it leaves out is told which field to write, in terms that are well typed; and what it is told to write is admitted.
#[test]
fn a_call_that_changes_a_field_which_it_leaves_out_is_told_to_write_it() {
    let text = |field: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata F : ℕ → Type 0 where\n  f : (n : ℕ) → F n\ndata St : Type 0 where\n  mk : {{n : ℕ}} → F n → ℕ → St\nrun : St → ℕ\nrun (mk {{n}} x zero) = n\nrun (mk {{n}} x (suc k)) = run (mk {field}(f (suc n)) k)\n"
        )
    };
    let t = the_refusal(&text(""));
    holds(
        &t.finding,
        "it passes `suc n`, where `n` is wanted (at type `ℕ`)",
    );
    holds(
        &t.advice,
        "write the implicit field `n` of `mk` at argument 1 out at the call, as `{n = suc n}`",
    );
    admitted(&text("{n = suc n} "));
}

/// A refusal counts the clauses of the function that it names, and not those of the whole block.
#[test]
fn the_clauses_of_a_function_in_a_mutual_block_are_counted_from_its_first() {
    let t = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nmutual\n  f : ℕ → ℕ\n  f zero = zero\n  f (suc n) = g n\n  g : ℕ → ℕ\n  g zero = zero\n  g (suc n) = f n\n  g k = k\n",
    );
    assert_eq!(t.declaration, "g");
    holds(&t.advice, "take clause 3 out");
}

/// In an `elim` expression, as in clauses: a face's refusal stands at the body of the one case that gives the value, and speaks of the case's fields and dimensions by the names that the case
/// gives them.
#[test]
fn in_an_elim_a_faces_refusal_stands_at_the_cases_body_and_goes_by_its_names() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let circle = format!(
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nparity : S¹ → ℕ\nparity = elim [ base ↦ zero | loop i ↦ suc zero ]\n"
    );
    let t = the_refusal(&circle);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(&circle[t.span.0 as usize..t.span.1 as usize], "suc zero");
    let line = format!(
        "{nat}data Sq : Type 0 where\n  pt : ℕ → Sq\n  ln : (n : ℕ) (i : 𝕀) → Sq [ i = 0 ↦ pt n | i = 1 ↦ pt (suc n) ]\n\ng : Sq → ℕ\ng s = elim s [ pt k ↦ k | ln m j ↦ m ]\n"
    );
    let t = the_refusal(&line);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    // (the last `m` of the text: the case's body)
    assert_eq!(
        t.span.0 as usize,
        line.rfind('m').expect("it is there"),
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "on the face `j = 1` the case `ln m j` gives `m`, where `suc m` is wanted",
    );
}

/// A face is checked above the node that takes a later argument's tuple apart. The refusal speaks of that argument as the clause writes it, by the names of the tuple's parts, and by no name that
/// antt makes up; so nothing that it shows is out of scope where it stands, at the clause's body.
#[test]
fn a_faces_refusal_shows_a_tuple_pattern_by_its_names() {
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D : Type 0 where\n  d0 : D\n  dl : (n : ℕ) (i : 𝕀) → D [ i = 0 ↦ d0 | i = 1 ↦ d0 ]\n\nf : D → ℕ × ℕ → ℕ\nf d0 (a , b) = a\nf (dl n i) (a , b) = suc a\n";
    let t = the_refusal(text);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(&text[t.span.0 as usize..t.span.1 as usize], "suc a");
    holds(
        &t.finding,
        "on the face `i = 0` the case `f (dl n i) (a , b)` gives `suc a`, where `a` is wanted",
    );
    assert!(!t.words.contains("not in scope"), "{}", t.words);
}

/// Under a written motive each case is a match of its own, whose columns are the constructor's fields and dimensions. There too a face's refusal stands at the case's body and goes by the case's
/// names. And a dimension that a case writes as `_` is told of as in clauses: where the text binds it.
#[test]
fn so_under_a_written_motive_and_of_a_dimension_that_a_case_writes_as_a_blank() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Sq : Type 0 where\n  pt : ℕ → Sq\n  ln : (n : ℕ) (i : 𝕀) → Sq [ i = 0 ↦ pt n | i = 1 ↦ pt (suc n) ]\n\n";
    let text = format!("{data}g : Sq → ℕ\ng s = elim s as (λ _. ℕ) [ pt k ↦ k | ln m j ↦ m ]\n");
    let t = the_refusal(&text);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(
        t.span.0 as usize,
        text.rfind('m').expect("it is there"),
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "on the face `j = 1` the case `ln m j` gives `m`, where `suc m` is wanted",
    );
    assert!(!t.words.contains("not in scope"), "{}", t.words);
    let t = the_refusal(&format!(
        "{data}g : Sq → ℕ\ng = elim [ pt k ↦ k | ln m _ ↦ m ]\n"
    ));
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.words,
        "the text binds it as `_`, at 10:28; write a name there first",
    );
}

/// What stands in a case of an `elim` is no argument of a function: it is not called "argument 2".
#[test]
fn a_field_of_a_case_is_not_called_an_argument() {
    let t = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata N : Type 0 where\n  lf : N\n  np : (c : ℕ) (i : 𝕀) → N [ i = 0 ↦ lf | i = 1 ↦ lf ]\n\na : N → ℕ\na x = elim x as (λ _. ℕ) [ lf ↦ zero | np c (i , j) ↦ zero ]\n",
    );
    assert_eq!(t.code, "match-pattern-at-a-dimension", "{}", t.words);
    holds(
        &t.finding,
        "a constructor, tuple or record pattern cannot stand at `i`: it is a dimension, which a pattern binds and does not match",
    );
    holds(&t.advice, "write a variable or `_` for the dimension `i`");
    assert!(!t.words.contains("argument"), "{}", t.words);
}

/// `(r → h)` at a field that has no hypothesis to name: the field goes by the name `r` that the text gives it, and by none that antt makes up.
#[test]
fn a_field_whose_hypothesis_cannot_be_named_goes_by_the_texts_name() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let t = the_refusal(&format!(
        "{nat}data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nf : L → ℕ\nf = elim [ nil ↦ zero | cons (a → h) t ↦ h ]\n"
    ));
    assert_eq!(
        t.code, "match-hypothesis-of-no-recursive-field",
        "{}",
        t.words
    );
    holds(
        &t.finding,
        "`h` names the hypothesis of `a`, which is no recursive field",
    );
    let t = the_refusal(&format!(
        "{nat}mutual\n  data Tree : Type 0 where\n    leaf : ℕ → Tree\n    node : Forest → Tree\n\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\na : Tree → ℕ\na t = elim t as (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ zero ]\n"
    ));
    assert_eq!(
        t.code, "match-hypothesis-where-no-motive-is-written",
        "{}",
        t.words
    );
    holds(&t.finding, "`f`");
    assert!(!t.finding.contains("`x`"), "{}", t.finding);
}

/// An index equation that cannot be solved is told at the pattern of the constructor in whose case it arose, and not at the first clause's pattern, in a clause with which nothing is wrong. (The
/// compiler before this one stood at that constructor's clause, whole, and in an `elim` at its case.)
#[test]
fn an_equations_refusal_stands_at_the_pattern_of_its_own_case() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\n\ndata Vv : ℕ → Type 0 where\n  v0 : (n : ℕ) → Vv n\n  v1 : (a b : ℕ) → Vv (a + b)\n\n";
    let at = |text: &str, t: &Told| text[t.span.0 as usize..t.span.1 as usize].to_string();
    // by clauses: the second clause's
    let text = format!("{data}f : (n : ℕ) → Vv (suc n) → ℕ\nf n (v0 k) = k\nf n (v1 a b) = a\n");
    let t = the_refusal(&text);
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    holds(&t.words, "in the case `f n (v1 a b)`");
    assert!(
        at(&text, &t).starts_with("v1"),
        "at `{}`: {}",
        at(&text, &t),
        t.words
    );
    // in an `elim`: the second case's
    let text =
        format!("{data}f : (n : ℕ) → Vv (suc n) → ℕ\nf n v = elim v [ v0 k ↦ k | v1 a b ↦ a ]\n");
    let t = the_refusal(&text);
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    assert!(
        at(&text, &t).starts_with("v1"),
        "at `{}`: {}",
        at(&text, &t),
        t.words
    );
    // two more, of which the compiler before this one refused the first at `same n ↦ n`, and admitted the second
    let pairs = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata E : ℕ → ℕ → Type 0 where\n  other : (a b : ℕ) → E a b\n  same : (n : ℕ) → E n n\n\ng : (h : ℕ → ℕ) (x : ℕ) → E (h x) (h x) → ℕ\n";
    for clauses in [
        "g h x e = elim e [ other a b ↦ a | same n ↦ n ]\n",
        "g h x (other a b) = a\ng h x (same n) = n\n",
    ] {
        let text = format!("{pairs}{clauses}");
        let t = the_refusal(&text);
        assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
        assert!(
            at(&text, &t).starts_with("same"),
            "at `{}`: {}",
            at(&text, &t),
            t.words
        );
    }
    // beneath another argument's match: the clause that makes the case, and not the first that writes the constructor
    let text = format!(
        "{data}f : ℕ → (n : ℕ) → Vv (suc n) → ℕ\nf zero n v = n\nf (suc j) n (v0 k) = k\nf (suc j) n (v1 a b) = a\n"
    );
    let t = the_refusal(&text);
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    assert!(
        at(&text, &t).starts_with("v1"),
        "at `{}`: {}",
        at(&text, &t),
        t.words
    );
}

/// 7.2b's refusal says what antt cannot TELL, and claims nothing that is untrue of the text; and of why a part of the side may compute further it says the one reason that stands at the part's head.
#[test]
fn a_side_that_may_become_a_variable_is_told_as_what_antt_cannot_tell() {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata E2 : ℕ × ℕ → Type 0 where\n  c2 : (c d : ℕ) → E2 (c , d)\n\n";
    let code = "match-side-of-an-equation-at-a-record-type-may-become-a-variable";
    // a variable from outside the match
    let t = the_refusal(&format!(
        "{data}mod _ (h : ℕ → ℕ) where\n  f : (p : ℕ × ℕ) → E2 (h p.0 , p.1) → ℕ\n  f p (c2 c d) = c\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
        "`h p.0` computes further at other values of `h`, which is bound outside the match; antt cannot tell that `(h p.0, p.1)` never becomes `p` itself, or a part of it",
    );
    holds(
        &t.advice,
        "declare the parts of `p` as arguments of their own",
    );
    // an outer head over ONE part of the variable: no value of `gs` makes `p` of it, and nothing says that one does
    let t = the_refusal(&format!(
        "{data}mod _ (gs : ℕ → ℕ × ℕ) where\n  f : (p : ℕ × ℕ) → E2 (gs p.1) → ℕ\n  f p (c2 c d) = c\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
        "at other values of `gs`, which is bound outside the match; antt cannot tell that `gs p.1` never becomes `p` itself",
    );
    assert!(!t.words.contains("could"), "{}", t.words);
    // a definition that is sealed here: which, and what to do about it
    let t = the_refusal(&format!(
        "{data}mk : ℕ × ℕ → ℕ × ℕ\nmk x = x\n\nf : (y : ℕ × ℕ) → E2 (mk y) → ℕ\nf y (c2 c d) = d\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
        "`(mk y).0` computes further where `scratch.T.mk`, which is sealed here, is unfolded; antt cannot tell that `mk y` never becomes `y` itself",
    );
    holds(
        &t.words,
        "to compute this value further antt would have to unfold `scratch.T.mk`",
    );
    holds(
        &t.words,
        "name it on an `unfolding` line under this declaration's signature",
    );
    assert!(!t.words.contains("bound outside the match"), "{}", t.words);
    // a definition with holes: a sketch is told to fill them, and not to change its signature
    let sketch = format!(
        "{data}same-pair : ℕ × ℕ → ℕ × ℕ\nsame-pair p = ?\n\nf : (x : ℕ × ℕ) → E2 (same-pair x) → ℕ\nf x (c2 c d) = c\n"
    );
    let all = told_with(&sketch, true);
    let t = (all.iter().find(|t| t.code == code)).unwrap_or_else(|| panic!("{}", said(&all)));
    holds(
        &t.finding,
        "computes further once the holes are filled: `same-pair` stands by its signature alone, since it or its `mutual` block has holes",
    );
    holds(&t.advice, "fill the holes of `same-pair`");
    assert!(
        !t.advice.contains("as arguments of their own"),
        "{}",
        t.advice
    );
}

/// Two advices of the record rule's refusals, which named what nobody wrote or what nobody can do. EACH WAY THAT IS ADVISED IS TAKEN HERE, AND ADMITTED.
#[test]
fn the_record_rules_refusals_advise_what_can_be_followed() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    // The first equation solves `p` whole; the second is stuck on the order of the constructor's own fields, which no order of the function's arguments changes.
    let head = format!(
        "{nat}data EP : ℕ × ℕ → ℕ → Type 0 where\n  ep : (c d : ℕ) → EP (d , c) c\n\nmod _ (k : ℕ → ℕ) where\n"
    );
    let code = "match-equation-solves-a-field-by-what-stands-after-it";
    let t = the_refusal(&format!(
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f p (ep c d) = c\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
        "an earlier equation has solved `p` whole, which leaves the constructor's fields in the order in which they are declared",
    );
    // (the case is shown as the clause writes it)
    holds(&t.words, "in the case `f p (ep c d)`");
    holds(
        &t.advice,
        "declare the parts of `p` as arguments of their own, or write a tuple or a record's pattern for `p`",
    );
    assert!(!t.advice.contains("before the argument"), "{}", t.advice);
    admitted(&format!(
        "{head}  f : (a b : ℕ) → EP (a , b) (k a) → ℕ\n  f a b (ep c d) = c\n"
    ));
    admitted(&format!(
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f (a , b) (ep c d) = c\n"
    ));
    // (where the clause writes that argument as a blank, it is told by its number)
    let t = the_refusal(&format!(
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f _ (ep c d) = c\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.advice,
        "declare the parts of argument 1 (`p`) as arguments of their own",
    );
    // The argument that is matched here has left the state, and has no name but one that antt made up: the two arguments are told by their numbers and by what matches them.
    let head = format!(
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\ndata Ep : ℕ × ℕ → Type 0 where\n  ep : (a b : ℕ) → Ep (a , b)\n\n"
    );
    let t = the_refusal(&format!(
        "{head}f : (p : ℕ × ℕ) → S¹ → Ep p → ℕ\nf p base (ep a b) = zero\nf p (loop i) (ep a b) = zero\n"
    ));
    assert_eq!(
        t.code, "match-equation-solves-across-a-dimension-with-faces",
        "{}",
        t.words
    );
    holds(&t.finding, "`p` stands before a dimension that has faces");
    holds(
        &t.advice,
        "declare argument 2, which the path constructor `loop` matches, before `p`, or after argument 3, which `ep` matches; or match it in the body by `elim`, or declare the parts of `p` as arguments of their own",
    );
    assert!(!t.advice.contains('x'), "{}", t.advice);
    admitted(&format!(
        "{head}f : S¹ → (p : ℕ × ℕ) → Ep p → ℕ\nf base p (ep a b) = zero\nf (loop i) p (ep a b) = zero\n"
    ));
    admitted(&format!(
        "{head}f : (p : ℕ × ℕ) → Ep p → S¹ → ℕ\nf p (ep a b) base = zero\nf p (ep a b) (loop i) = zero\n"
    ));
    admitted(&format!(
        "{head}f : (p : ℕ × ℕ) → S¹ → Ep p → ℕ\nf p s (ep a b) = elim s [ base ↦ zero | loop i ↦ zero ]\n"
    ));
    admitted(&format!(
        "{head}f : (c d : ℕ) → S¹ → Ep (c , d) → ℕ\nf c d base (ep a b) = zero\nf c d (loop i) (ep a b) = zero\n"
    ));
}

/// A face is checked above the node that matches a later argument: the refusal shows that argument as a variable, by a name that antt has made up. The clauses MATCH it, so there is no place in the text
/// to name it: it is told as what it is, and nobody is advised to name it on the left.
#[test]
fn an_argument_that_the_clauses_match_is_not_advised_to_be_named() {
    let t = the_refusal(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nw3 : S¹ → ℕ → ℕ\nw3 base zero = suc zero\nw3 base (suc k) = suc k\nw3 (loop j) zero = zero\nw3 (loop j) (suc k) = suc k\n",
    );
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    holds(
        &t.words,
        "stands for argument 2, which the clauses match: it has no name in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in its place",
    );
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    // (the advice is printed first: it shows no name that only the sentence explains)
    holds(
        &t.advice,
        "make the case `w3 (loop j) _` compute to the wanted value on the face `j = 0`",
    );
}

/// Where a match is "not supported yet", the refusal says what to write instead. EACH WAY THAT IS ADVISED IS TAKEN HERE, AS AN AUTHOR WOULD TAKE IT, AND ADMITTED: 10 ways, of the 7 such codes
/// that a text is known to draw. A row: the code; a text that draws it; what its advice must say; the ways, each with what it is.
#[test]
fn what_is_advised_where_a_match_is_not_supported_yet_is_admitted() {
    #[allow(clippy::type_complexity)]
    let rows: &[(&str, &str, &str, &[(&str, &str)])] = &[
        (
            "match-call-beside-a-dimension-or-an-argument-at-a-pretype",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → (i : 𝕀) → ℕ [ i = 0 ↦ zero ] → ℕ\nf zero = λ i x. zero\nf (suc n) = λ i x. f n i x\n",
            "take `i`, and every argument after it that the body binds, on the left of the `=`",
            &[(
                "on the left",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → (i : 𝕀) → ℕ [ i = 0 ↦ zero ] → ℕ\nf zero i x = zero\nf (suc n) i x = f n i x\n",
            )],
        ),
        (
            "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  f : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ\n  f zero = λ k s. zero\n  f (suc n) = λ k s. g n k s\n\n  g : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ\n  g zero = λ k s. zero\n  g (suc n) = λ k s. f n k s\n",
            "declare `k` as a module's parameter, and with it every other argument that is a dimension or stands at a pretype",
            &[(
                "both as a module's parameters",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmod _ (k : 𝕀) (s : ℕ [ k = 0 ↦ zero ]) where\n  mutual\n    f : ℕ → ℕ\n    f zero = zero\n    f (suc n) = g n\n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f n\n",
            )],
        ),
        (
            "match-mutual-functions-differ-in-parameters",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A B : Type 0) where\n  abbrev mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest B → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
            "give the types on which the block's functions recurse the same parameters",
            &[(
                "the same parameters",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
            )],
        ),
        (
            "match-mutual-functions-differ-in-the-kind-of-a-parameter",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  abbrev mutual\n    sizeT : {X : Type 0} → Tree X → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
            "give parameter 1 of the recursion's type in the same way in every function of the block",
            &[
                (
                    "an argument in both",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmutual\n  sizeT : {X : Type 0} → Tree X → ℕ\n  sizeT (node a f) = suc (sizeF f)\n  sizeF : {X : Type 0} → Forest X → ℕ\n  sizeF fnil        = zero\n  sizeF (fcons t f) = sizeT t\n",
                ),
                (
                    "the module's in both",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
                ),
            ],
        ),
        (
            "match-pattern-at-a-pretype",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ\nf i zero = zero\nf i (suc n) = n\n",
            "name argument 2 (`y`), and take it apart in the body",
            &[(
                "named, and taken apart in the body",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ\nf i y = elim y [ zero ↦ zero | suc n ↦ n ]\n",
            )],
        ),
        (
            "match-proof-among-the-arguments",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf true k = zero\nf false k = zero\n",
            "take the arguments by names alone, in one clause (the hypothesis itself takes no pattern), and match in its body, by `elim` or in a helper under `where`",
            &[
                (
                    "names alone, elim in the body",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf b k = elim b [ true ↦ zero | false ↦ zero ]\n",
                ),
                (
                    "names alone, a helper under where",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf b k = go b\n  where\n    go : Bool → ℕ\n    go true = zero\n    go false = zero\n",
                ),
            ],
        ),
        (
            "match-proof-among-the-arguments",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata ⊥ : Type 0 where\n\nf : ⊥ → (k : 𝕀) → [ k = 0 ] → ℕ\nf y k = elim y [ ]\n",
            "write it under a `let`, as in `let z = … in elim y [ ]`",
            &[(
                "under a let",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata ⊥ : Type 0 where\n\nf : ⊥ → (k : 𝕀) → [ k = 0 ] → ℕ\nf y k = let z = zero in elim y [ ]\n",
            )],
        ),
    ];
    for (code, text, advice, ways) in rows {
        let t = the_refusal(text);
        assert_eq!(t.code, *code, "{}", t.words);
        holds(&t.advice, advice);
        for (way, taken) in *ways {
            let all = told(taken);
            assert!(all.is_empty(), "{code}: {way}: {}", said(&all));
        }
    }
}

/// A match that waits for what nothing decides says what of the TEXT it has to look into, names what is open, says whose it is, and names the edit. The
/// form's own function type, which nobody wrote, is not shown.
#[test]
fn an_elim_that_waits_says_what_of_the_text_it_looks_into() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let code = "match-needs-what-is-still-open";
    // with no scrutinee, at a type that is itself what is open
    let t = the_refusal(&format!(
        "{nat}app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\nelim-there : ℕ\nelim-there = app (λ x. zero) (elim [ zero ↦ zero | suc n ↦ zero ])\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
        "`elim [ … ]` without a scrutinee is a function of the value it matches, but the type expected here is not yet determined: it waits for `?0` — here `?0` is the implicit argument {A} of `app`",
    );
    holds(&t.advice, "give it as `app {A = …}`");
    // the type of what is matched on is open: of the scrutinee, of the form's own argument, of a field under a nested pattern
    let open = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ng : {A : Type 0} → (ℕ → A) → ℕ → A\ng f n = f n\n\non : {A : Type 0} → (A → ℕ) → ℕ\non f = zero\n\nnone : {A : Type 0} → ℕ → List A\nnone n = nil\n\n";
    for (body, advice) in [
        (
            "elim (g (λ x. elim e [ ]) t) [ zero ↦ zero | suc k ↦ k ]",
            "give it as `g {A = …}`",
        ),
        (
            "on (elim [ zero ↦ zero | suc k ↦ k ])",
            "give it as `on {A = …}`",
        ),
        (
            "elim (none t) [ nil ↦ zero | cons zero r ↦ zero | cons (suc k) r ↦ k ]",
            "give it as `none {A = …}`",
        ),
    ] {
        let t = the_refusal(&format!("{nat}{open}f : ⊥ → ℕ → ℕ\nf e t = {body}\n"));
        assert_eq!(t.code, code, "{}", t.words);
        holds(
            &t.finding,
            "the type of what this `elim` matches on here is not yet determined: it waits for `?0`",
        );
        holds(&t.advice, advice);
    }
    // an index is open
    let t = the_refusal(&format!(
        "{nat}data At : ℕ → Type 0 where\n  here : At zero\n\nany : {{v : ℕ}} → ⊥ → At v\nany e = elim e [ ]\n\nf : ⊥ → ℕ\nf e = elim (any e) [ here ↦ zero ]\n"
    ));
    assert_eq!(t.code, code, "{}", t.words);
    holds(
        &t.finding,
