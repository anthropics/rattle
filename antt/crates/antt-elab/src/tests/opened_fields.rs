// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A record that opens a field `m`, a parent: where `c`'s record has no field `x`, `c.x` means `c.m.x`, and so on down
//! ([`crate::elab::Elab::record_sig`] for what is asked where the record is declared).

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_text::digest::Hashed as _;

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data At (n : ℕ) : Type 0 where
  at : At n

record P0 : Type 0 where
  start : ℕ
  i : ℕ

record P1 : Type 0 where
  before : P0
  open before use *
  known : At before.start

record P2 : Type 0 where
  before : P1
  open before use *
  last : At before.before.i

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&src, options)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
}

/// A name in the list of an `open` line is found as `c.x` finds it.
#[test]
fn the_list_of_an_open_line_looks_through_a_parent() {
    let c = check(
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start → At s\n  t a = a\n",
    );
    admitted(&c, "t");
    let c = check(
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start\n  t = ?\n",
    );
    let goal = &decl(&c, "t").goals[0];
    assert_eq!(goal.goal.as_ref().expect("a goal").glued, "At s");
    assert_eq!(goal.opened.len(), 1);
    let c = check("t : P2 → ℕ\nt c = ?\n  where\n    open c use start as s, before.i\n");
    assert_eq!(decl(&c, "t").goals[0].opened.len(), 2);
}

/// The words of `name`'s one error.
#[track_caller]
fn refused(c: &Checked, name: &str) -> String {
    let [e] = &decl(c, name).errors[..] else {
        panic!("{name} has not one error: {:?}", decl(c, name).errors)
    };
    e.words().into_owned()
}

/// The kernel's hash of the body of the admitted definition `name`.
#[track_caller]
fn body(c: &Checked, name: &str) -> String {
    admitted(c, name);
    let d = c.globals.lookup(&super::own(name)).expect("a definition");
    format!("{:?}", c.globals.body_hash(d).expect("a body"))
}

/// The kernel gets the long path: the two texts make one term.
#[test]
fn a_field_further_down_is_found_and_the_kernel_sees_the_long_path() {
    let c = check(
        "short : P2 → ℕ
short c = c.start
long : P2 → ℕ
long c = c.before.before.start

short1 : (c : P2) → At c.start
short1 c = c.known
long1 : (c : P2) → At c.before.before.start
long1 c = c.before.known

own : (c : P2) → At c.i
own c = c.last

dotted : P2 → ℕ
dotted c = c.start
",
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short1"), body(&c, "long1"));
    assert_eq!(body(&c, "dotted"), body(&c, "long"));
    admitted(&c, "own");
}

/// Every record of a chain may call its parent the same: a record's own field is found first, so `c.before.before` stays a path.
#[test]
fn a_path_that_ends_in_a_whole_earlier_record_stays_as_it_is() {
    let c = check(
        "one : P2 → P1
one c = c.before
two : P2 → P0
two c = c.before.before
three : P2 → ℕ
three c = c.before.before.before
",
    );
    admitted(&c, "one");
    admitted(&c, "two");
    assert!(refused(&c, "three").starts_with("record `P0` has no field `before`"));
}

#[test]
fn a_field_that_is_nowhere_is_refused_with_the_fields_of_the_parents_too() {
    let c = check("f : P2 → ℕ\nf c = c.nowhere\ng : P0 → ℕ\ng c = c.nowhere\n");
    assert_eq!(
        refused(&c, "f"),
        "record `P2` has no field `nowhere` — the fields that can be named here are `before`, `last`, `known`, `start`, `i`"
    );
    assert_eq!(
        refused(&c, "g"),
        "record `P0` has no field `nowhere` — the fields that can be named here are `start`, `i`"
    );
}

/// Which record a value is of goes by the head of its type once that is computed, as for a field of the record itself. So the short path is read wherever the
/// long one is, and nowhere else.
#[test]
fn the_record_is_found_by_the_computed_head_of_the_type() {
    let c = check(
        "abbrev A2 : Type 0
A2 = P2
through-an-abbrev : A2 → ℕ
through-an-abbrev c = c.start

D2 : Type 0
D2 = P2
shut : D2 → ℕ
shut c = c.start
shut-long : D2 → ℕ
shut-long c = c.before.before.start
unfolded : D2 → ℕ
unfolding D2
unfolded c = c.start

abbrev F : ℕ → Type 0
F zero = P2
F (suc n) = ℕ
stuck : (n : ℕ) → F n → ℕ
stuck n c = c.start
computed : F zero → ℕ
computed c = c.start

ap' : {A B : Type 0} → (A → B) → A → B
ap' f a = f a
solved-later : P2 → ℕ
solved-later c = ap' (λ r. r.start) c
never-solved : ℕ
never-solved = (λ r. r.start) ?

of-a-subtype : (i : 𝕀) (d : P2) → P2 [ i = 0 ↦ d ] → ℕ
of-a-subtype i d c = c.start
of-a-call : (ℕ → P2) → ℕ
of-a-call f = (f zero).start
",
    );
    for name in [
        "through-an-abbrev",
        "unfolded",
        "computed",
        "solved-later",
        "of-a-subtype",
        "of-a-call",
    ] {
        admitted(&c, name);
    }
    // (the same refusal, word for word but for the field, as the long path gets)
    assert_eq!(
        refused(&c, "shut").replace(".start", ".before"),
        refused(&c, "shut-long")
    );
    assert!(
        refused(&c, "stuck")
            .starts_with("`.start` projects from a record, but this has type `F n`"),
        "{}",
        refused(&c, "stuck")
    );
    assert!(!decl(&c, "never-solved").errors.is_empty());
}

/// A text that is admitted stays admitted, and means the same, when a term is put in for a variable: which fields are put in hangs on the records' declarations alone.
#[test]
fn what_is_put_in_is_stable_under_substitution() {
    let c = check(
        "record Q (n : ℕ) : Type 0 where
  before : P2
  open before use *
  here : At n

open-term : (n : ℕ) → Q n → ℕ
open-term n c = c.start
closed-term : Q zero → ℕ
closed-term c = c.start
closed-long : Q zero → ℕ
closed-long c = c.before.before.before.start

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
instance-of : (c : Q zero) → open-term zero c ≡ closed-term c
unfolding open-term closed-term
instance-of c = λ i. c.start
",
    );
    admitted(&c, "open-term");
    assert_eq!(body(&c, "closed-term"), body(&c, "closed-long"));
    admitted(&c, "instance-of");
}

/// What can be reached from a record is a fact of its declaration, where nothing unfolds but an `abbrev`.
#[test]
fn the_fields_type_is_a_declared_record() {
    let c = check(
        "abbrev A0 : Type 0
A0 = P0
record ThroughAnAbbrev : Type 0 where
  f : A0
  open f use *

record AtAParameter (A : Type 0) : Type 0 where
  f : A
  open f use *

D0 : Type 0
D0 = P0
record AtAShutDefinition : Type 0 where
  f : D0
  open f use *

record AtADataType : Type 0 where
  f : ℕ
  open f use *

record AtARecordWithNoName : Type 0 where
  f : record { x : ℕ }
  open f use *

record AtAProduct : Type 0 where
  f : ℕ × ℕ
  open f use *

record AtAFunction : Type 0 where
  f : ℕ → P0
  open f use *

used : ThroughAnAbbrev → ℕ
used c = c.start
",
    );
    admitted(&c, "ThroughAnAbbrev");
    admitted(&c, "used");
    for (name, ty) in [
        ("AtAParameter", "A"),
        ("AtAShutDefinition", "D0"),
        ("AtADataType", "ℕ"),
        ("AtARecordWithNoName", "record {x : ℕ}"),
        ("AtAProduct", "ℕ × ℕ"),
        ("AtAFunction", "ℕ → P0"),
    ] {
        let said = refused(&c, name);
        let begins = format!(
            "a field can be opened if its type is a declared record, and `{ty}` is not one"
        );
        assert!(said.starts_with(&begins), "{name}: {said}");
    }
}

/// A field named like one further down is refused where its record is declared.
#[test]
fn a_clash_of_names() {
    let c = check(
        "record N1 : Type 0 where
  before : P0
  open before use *
  i : At zero

record N2 : Type 0 where
  before : P1
  open before use *
  start : At zero

record Unmarked : Type 0 where
  back : P1
  open back use *
  before : ℕ
",
    );
    {
        assert_eq!(
            refused(&c, "N1"),
            "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
        );
        assert_eq!(
            refused(&c, "N2"),
            "the field `start` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
        );
        assert_eq!(
            refused(&c, "Unmarked"),
            "the field `before` is named like a field of record `P1`, to which this record's `open` leads: rename one of them"
        );
    }
}

/// Behind lines whose types are written records, a line's type may go by the arguments and fields on the way.
#[test]
fn a_clash_behind_a_type_that_is_computed() {
    let c = check(
        "abbrev Same : ℕ → Type 0
Same n = P0

record Low (n : ℕ) : Type 0 where
  count : ℕ
  picked : Same count
  open picked use *

record Mid (n : ℕ) : Type 0 where
  size : ℕ
  low : Low size
  open low use *

record High : Type 0 where
  size' : ℕ
  mid : Mid size'
  open mid use *
  bare : At start

record Clash : Type 0 where
  high : High
  open high use *
  i : ℕ
",
    );
    admitted(&c, "High");
    assert_eq!(
        refused(&c, "Clash"),
        "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
    );
}

/// A pattern and a literal name a record's own fields.
#[test]
fn a_pattern_and_a_literal_look_through_nothing() {
    let c = check(
        "pattern : P1 → ℕ
pattern = λ record { before = b ; known = k ; start = s }. s
own-pattern : P1 → ℕ
own-pattern = λ record { before = b ; known = k }. b.start
literal : P0 → P1
literal p = record { start = zero ; i = zero ; known = at }
own-literal : P0 → P1
own-literal p = record { before = p ; known = at }
",
    );
    assert!(!decl(&c, "pattern").errors.is_empty());
    assert!(!decl(&c, "literal").errors.is_empty());
    admitted(&c, "own-pattern");
    admitted(&c, "own-literal");
}

/// A chain of `n` records, each with a field of its own, and the two paths from the last to the first one's field.
fn chain(n: usize) -> String {
    use std::fmt::Write as _;
    let mut text = String::from("record C0 : Type 0 where\n  x0 : ℕ\n\n");
    for k in 1..=n {
        let _ = write!(
            text,
            "record C{k} : Type 0 where\n  before : C{}\n  open before use *\n  x{k} : ℕ\n\n",
            k - 1
        );
    }
    let _ = write!(
        text,
        "short : C{n} → ℕ\nshort c = c.x0\nlong : C{n} → ℕ\nlong c = (c{}).x0\nnowhere : C{n} → ℕ\nnowhere c = c.y\n",
        ".before".repeat(n)
    );
    text
}

/// The longest chain in Rattle's tree has 49 links. The looking is a loop, so a far longer one takes no stack.
#[test]
fn a_long_chain() {
    for n in [49, 1000] {
        let c = check(&chain(n));
        assert_eq!(body(&c, "short"), body(&c, "long"), "{n}");
        assert!(
            refused(&c, "nowhere").starts_with(&format!("record `C{n}` has no field `y`")),
            "{n}"
        );
        // (the short path costs no more than a fixed share over the long one)
        let steps = |name| decl(&c, name).steps.elaboration;
        assert!(
            steps("short") <= steps("long") * 2 + 100,
            "{n}: {} against {}",
            steps("short"),
            steps("long")
        );
    }
}

/// The type of `name`'s one goal, as stated.
#[track_caller]
fn goal(c: &Checked, name: &str) -> String {
    let [goal] = &decl(c, name).goals[..] else {
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
    };
    goal.goal.as_ref().expect("a type").glued.clone()
}

/// A goal shows the short path where the declared types tell the record, and what it shows is read back as the same type.
#[test]
fn a_goal_shows_the_short_path_and_the_short_path_reads_back() {
    let stated = [
        // (the statement as its author wrote it, long; what the goal shows)
        ("At c.before.before.start", "At c.start"),
        ("At c.before.before.i", "At c.i"),
        // (a path that ends in a whole earlier record stays)
        ("Whole c.before.before", "Whole c.before.before"),
        ("Whole1 c.before", "Whole1 c.before"),
        // (from a call, which stands in parentheses)
        (
            "(f : ℕ → P2) → At (f zero).before.before.start",
            "At (f 0).start",
        ),
    ];
    let mut text = String::from(
        "data Whole (p : P0) : Type 0 where\n  whole : Whole p\ndata Whole1 (p : P1) : Type 0 where\n  whole1 : Whole1 p\n",
    );
    for (k, (long, _)) in stated.iter().enumerate() {
        let binds = if long.starts_with("(f") { " f" } else { "" };
        text += &format!("g{k} : (c : P2) → {long}\ng{k} c{binds} = ?\n");
    }
    let c = check(&text);
    let mut back = text.clone();
    for (k, (long, short)) in stated.iter().enumerate() {
        assert_eq!(goal(&c, &format!("g{k}")), *short, "{long}");
        // (the print, pasted where the statement stood, states the same: the one is handed over for the other)
        let (binder, result) = match long.strip_prefix("(f : ℕ → P2) → ") {
            Some(result) => ("(f : ℕ → P2) ", result),
            None => ("", *long),
        };
        let f = if binder.is_empty() { "" } else { " f" };
        back += &format!("b{k} : (c : P2) {binder}→ {result} → {short}\nb{k} c{f} x = x\n");
    }
    let c = check(&back);
    (0..stated.len()).for_each(|k| admitted(&c, &format!("b{k}")));
}

/// Parents that are named after places reach a whole earlier record from any later one, and it is shown so. A parent named like the one above it is no clash, and the nearest is meant.
#[test]
fn a_parents_own_name_reaches_a_whole_earlier_record() {
    let c = check(
        "data Is (p : P0) : Type 0 where
  is : Is p
record Q1 : Type 0 where
  at-start : P0
  open at-start use *
  a : ℕ
record Q2 : Type 0 where
  at-loop : Q1
  open at-loop use *
  b : ℕ
short : Q2 → P0
short c = c.at-start
long : Q2 → P0
long c = c.at-loop.at-start
shown : (c : Q2) → Is c.at-loop.at-start
shown c = ?
record Q3 : Type 0 where
  at-start : Q2
  open at-start use *
nearest : Q3 → Q2
nearest c = c.at-start
",
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(goal(&c, "shown"), "Is c.at-start");
    admitted(&c, "nearest");
}

/// A plain `open` is seen in its module and below it, `pub open` everywhere. A private field down the chain clashes as a public one does, behind a plain `open` too.
#[test]
fn what_is_private_down_the_chain() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At (n : ℕ) : Type 0 where\n\npub record T : Type 0 where\n  pub x : ℕ\n  y : ℕ\n\n\
               pub record Wide : Type 0 where\n  pub t : T\n  pub open t use *\n\npub record Shut : Type 0 where\n  pub t : T\n  open t use *\n\npub home : Shut → ℕ\nhome c = c.x\n";
    let app = "from lib.Low use ℕ, At, T, Wide, Shut\n\nwide : Wide → ℕ\nwide c = c.x\n\nhidden : Wide → ℕ\nhidden c = c.y\n\nshut : Shut → ℕ\nshut c = c.x\n\n\
               shown : (c : Shut) → At c.t.x\nshown c = ?\n\nrecord R : Type 0 where\n  m : T\n  open m use *\n  y : ℕ\n\nrecord S : Type 0 where\n  m : Shut\n  open m use *\n  x : ℕ\n\n\
               record Z : Type 0 where\n  t : Shut\n  open t use *\n\nlisted : Z → ℕ\nlisted c = ?\n";
    let from = |module: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let low = [("lib.Low".to_string(), low.to_string())];
            let mut low = crate::session::MemoryModules(low.into_iter().collect());
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            crate::session::check_with(app, module, &mut low, options)
        })
    };
    let (outside, below) = (from("lib.App"), from("lib.Low.Below"));
    assert!(refused(&outside, "hidden").contains("the field `y` of record `T` is private"));
    assert!(refused(&outside, "shut").starts_with("record `Shut` has no field `x`"));
    assert_eq!(goal(&outside, "shown"), "At c.t.x");
    assert_eq!(goal(&below, "shown"), "At c.x");
    // (`c.t` means the nearer field, so the one behind it is not listed under that name)
    let listed = crate::report::lines_beside_the_context(&decl(&outside, "listed").goals[0]);
    assert_eq!(listed, ["c.t : Shut"]);
    for name in ["hidden", "shut"] {
        assert_eq!(decl(&below, name).status, Status::Admitted, "{name}");
    }
    for c in [&outside, &below] {
        assert_eq!(decl(c, "wide").status, Status::Admitted);
        assert!(refused(c, "R").starts_with("the field `y` is named like a field of record `T`"));
        assert!(refused(c, "S").starts_with("the field `x` is named like a field of record `T`"));
    }
}

/// A label that is a number is a label like another.
#[test]
fn a_number_is_looked_for_too() {
    let c = check(
        "record N0 : Type 0 where
  0 : ℕ
  1 : ℕ
record N1 : Type 0 where
  before : N0
  open before use *
  2 : ℕ
record Clash : Type 0 where
