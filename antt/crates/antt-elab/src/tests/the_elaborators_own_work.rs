// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank costs where its type or its value is large as a tree, and what is told of a blank that is left open.

use super::growth::grows_less_than;
use crate::elab::error::ElabError;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

data Pin : (Tr → Tr → Tr) → Type 0 where
  pin : (f : Tr → Tr → Tr) → Pin f

take : (A : Type 0) → A → ℕ
take A a = zero

both : ℕ → ℕ → ℕ
both a b = a

keep : {A B : Type 0} → A → B → B
keep a b = b

idf : {B : Type 0} → B → B
idf b = b

record One : Type 0 where

-- (by cases, so that under a variable in the place of `n` the field's type is stuck, and the formers do not say the universe of `b.T`)
abbrev Sel : ℕ → Type 1
Sel zero = Type 0
Sel (suc n) = Type 0

record Box (n : ℕ) : Type 1 where
  T : Sel n

-- takes 2 ^ n steps
abbrev g : ℕ → ℕ → ℕ
g zero b = b
g (suc a) b = g a (suc (g a b))

abbrev F : ℕ → Type 0
F zero = One
F (suc n) = One

data Eqv : ℕ → ℕ → Type 0 where
  rf : (n : ℕ) → Eqv n n

data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

data VV : ℕ → Type 0 where
  mk : (n : ℕ) → VV n

wait : {a b : ℕ} → Eqv (g a zero) (suc b) → Is a → ℕ
wait e i = zero

abbrev Tel : ℕ → (Tr → Tr → Tr) → Tr → Type 0
Tel zero f s = ℕ
Tel (suc n) f s = P s → Tel n f (f s s)

via : {f : Tr → Tr → Tr} → (s : Tr) → (n : ℕ) → Tel n f s → Pin f → ℕ
via s n h p = zero

";

fn with<R: Send + 'static>(
    src: &str,
    steps: Option<u64>,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| {
        let on = CheckOptions::on(stack);
        let options = CheckOptions {
            limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
            ..on
        };
        f(&check_file_with(&src, options))
    })
}

/// `t s = via s depth (λ h₁ … h_depth. body) (pin node)`: the state of each hypothesis stands on `{f}`, which is solved after `body` is read.
fn through_a_later_solution(depth: usize, body: &str) -> String {
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    format!(
        "t : (s : Tr) → ℕ\nt s = via s {number} (λ {}. {body}) (pin node)\n",
        hypotheses.join(" ")
    )
}

fn refusal(c: &Checked) -> ElabError {
    let t = c.decls.iter().find(|d| d.name == "t").expect("t");
    assert_eq!(t.status, Status::Rejected);
    assert!(t.errors[0].at_a_limit(), "{}", t.errors[0].words());
    t.errors[0].clone()
}

/// The state of each hypothesis holds the one before it twice, through a blank that is solved late: few nodes, and a tree of 2ⁿ. Neither to tell of a blank beneath them nor to solve one by
/// the last of them writes that tree out.
#[test]
fn a_blank_beneath_a_chain_that_runs_through_a_later_solution_costs_the_chain() {
    for (body, want) in [
        ("take ℕ _", Status::Unsolved),
        ("both (take ℕ _) (take ℕ _)", Status::Unsolved),
        ("take ℕ ?", Status::HasHoles),
        ("keep LAST zero", Status::Admitted),
        ("take ℕ zero", Status::Admitted),
    ] {
        grows_less_than(16, [10, 40], want, |n| {
            format!(
                "{PRELUDE}{}",
                through_a_later_solution(n, &body.replace("LAST", &format!("h{n}")))
            )
        });
    }
}

/// Nothing else decides the blank, so the cases of `dear` are run, and the first would take 2 ^ 30 steps, far past their share. The blank is told as unsolved.
#[test]
fn a_stop_in_a_case_that_is_run_for_a_blank_leaves_it_unsolved() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data Tag (n : N) : Type 0 where\n  tag : Tag n\n\
        abbrev double : N → N\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\
        abbrev two-to : N → N\ntwo-to zero = 1\ntwo-to (suc n) = double (two-to n)\n\
        abbrev last : N → N → N\nlast zero m = m\nlast (suc n) m = last n n\n\
        abbrev dear : N → N\ndear zero = last (two-to 30) zero\ndear (suc n) = n\n\
        abbrev it : (n : N) → Tag (dear n) → N\nit n t = n\n\
        t : (x : N) → Tag (dear x) → N\nt x h = it _ h\n";
    with(text, None, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Unsolved, "{:?}", t.errors);
    });
}

/// Of a note on what would fit a blank, the words that name the term and the blank.
fn what_fits(words: &str) -> &str {
    let first = words.split(". ").next().unwrap_or("");
    first.split(": write it").next().unwrap_or("")
}

/// A trial run guesses what is open, for a note alone. `fits`: each blank is told its term, by the names of the text, and stays unsolved. `wrong`: the
/// guess is refuted later, so nothing is told. `half`: a blank is left that no call shows, so nothing is told either. `case`: the text may not write `y` inside the case.
/// `sig`: blanks of a signature. `bad`: with them guessed the body is refused, so nothing is told. `form`: the guess is the constant of an `unfold … in`, which has no text.
#[test]
fn a_note_says_what_would_fit_a_blank() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        two-ways : (a b : B) → Tag (and a b) → Tag (and b a) → B\ntwo-ways a b t u = a\n\
        more : (a b c : B) → Tag (and a b) → B\nmore a b c t = a\n\
        fits : (f : B → B) (x y : B) → Tag (and (f x) y) → B\nfits g u v t = left _ _ t\n\
        wrong : (x y : B) → Tag (and x y) → Tag (and (and x y) yes) → B\nwrong x y t u = two-ways _ _ t u\n\
        half : (x y : B) → Tag (and x y) → B\nhalf x y t = more _ _ _ t\n\
        case : (x y : B) → Tag (and x y) → B\ncase x y t = elim y [ yes ↦ left _ _ t | no ↦ no ]\n\
        sig : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nsig x y t p = x\n\
        bad : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nbad x y t p = p\n\
        form : (l : B) × Path B l l\nform = (unfold left in left yes yes tag, λ i. _)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let first = |words: &String| what_fits(words).to_string();
            d.notes.iter().map(|(_, words)| first(words)).collect()
        };
        assert_eq!(told("fits"), ["`(g u)` fits `_`", "`v` fits `_`"]);
        // (the first sentence is the note's first line)
        let fits = c.decls.iter().find(|d| d.name == "fits").expect("declared");
        let first = fits.notes[0].1.split(". ").next();
        assert!(first.is_some_and(|first| first.contains("`search L`")));
        assert!(told("wrong").is_empty() && told("half").is_empty());
        assert_eq!(told("sig"), ["`x` fits `_`", "`y` fits `_`"]);
        assert!(told("bad").is_empty());
        assert!(!told("form").iter().any(|it| it.contains(" fits ")));
        assert_eq!(told("case"), ["`x` fits `_`"]);
    });
}

/// A tactic's call that is refused for a blank in what it rewrites is told what fits, and stays refused. `wrong`: with the guess the call finds nothing to rewrite, so nothing is told.
#[test]
fn a_note_says_what_would_fit_a_blank_that_a_call_needs() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → Tag a\nleft a b t = tag\n\
        by-rw : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-rw x y z e t = rw e at (left _ _ t)\n\
        by-simp : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-simp x y z e t = simp e at (left _ _ t)\n\
        wrong : (x y z : B) → Path B y z → Tag (and x y) → Tag z\nwrong x y z e t = rw e at (left _ _ t)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<&str> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Rejected, "{name}");
            d.notes.iter().map(|(_, words)| what_fits(words)).collect()
        };
        assert_eq!(told("by-rw"), ["`x` fits `_`", "`y` fits `_`"]);
        assert_eq!(told("by-simp"), told("by-rw"));
        assert!(told("wrong").is_empty());
    });
    // (what the guess lets the run come to is dear, in place or in a call: the refusal stays, and names no limit)
    let dear = "data N : Type 0 where\n  z : N\n  s : N → N\n\
        abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\
        abbrev ex : N → N\nex z = s z\nex (s n) = dbl (ex n)\n\
        abbrev ev : N → B\nev z = yes\nev (s z) = no\nev (s (s n)) = ev n\n\
        in-place : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-place x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n\
        in-a-call : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-a-call x y w e t = let h : Tag w = rw e at (left _ _ t) in cc\n\
        bounded : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 18)) yes\n\
        bounded x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n";
    with(&format!("{text}{dear}"), Some(300_000), |c| {
        for d in c.decls.iter().filter(|d| d.name.starts_with("in-")) {
            assert!(!d.errors[0].at_a_limit(), "{}: {:?}", d.name, d.errors);
        }
    });
    // (the run's bound holds after the call, so it does not finish this one)
    let only = dear.replace("ex 30", "ex 1");
    with(&format!("{text}{only}"), None, |c| {
        let told = |name: &str| (c.decls.iter()).any(|d| d.name == name && !d.notes.is_empty());
        assert!(told("in-place") && !told("bounded"));
    });
}

/// A clause that covers several cases is read once for each, and what is told of a blank serves them all: the clause's own name for the case's value, where it has the blank's type. `same`: one
/// term in each case. `forced`: one case needs no guess. `unnamed`, `hidden` and `matched`: the text has no name that it may write for the value. `first`: the call is refused, and the blank is told all the same.
#[test]
fn a_note_on_a_blank_serves_every_case_that_its_clause_covers() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\
        data Tag (n : N) : Type 0 where\ndata Shows (l : L N) : Type 0 where\n\
        abbrev len : {A : Type 0} → L A → N\nlen nil = zero\nlen (cons x xs) = suc (len xs)\n\
        one : (a : L N) → Tag (len a) → N\none a t = zero\n\
        lists : (a : L (L N)) → Tag (len a) → N\nlists a t = zero\n\
        name : (c : L N) → Tag (len c) → N\nname (cons a (cons b c)) t = zero\nname c t = one _ t\n\
        inside : (c : L N) → Tag (len (cons zero c)) → N\ninside nil t = zero\ninside c t = one _ t\n\
        typed : L N → Tag (len {A = L N} nil) → N\ntyped (cons a c) t = zero\ntyped c t = lists _ t\n\
        same : L N → Tag (len {A = N} nil) → N\nsame (cons a (cons b c)) t = zero\nsame c t = one _ t\n\
        abbrev G : N → L N → Type 0\nG zero l = Shows l\nG (suc n) l = Tag (len l)\n\
        abbrev pick : N → L N → L N\npick zero l = l\npick (suc n) l = nil\n\
        at : (n : N) (l : L N) → G n l → N\nat n l g = n\n\
        forced : (n : N) (l : L N) → G n (pick n l) → N\nforced (suc (suc k)) l g = zero\nforced n l g = at n _ g\n\
        unnamed : (c : L N) → Tag (len c) → N\nunnamed (cons a (cons b c)) t = zero\nunnamed _ t = one _ t\n\
        hidden : (c : L N) → Tag (len c) → N\nhidden (cons a (cons b c)) t = zero\nhidden c t = let c : N = zero in one _ t\n\
        matched : (c : L N) → Tag (len c) → N\nmatched (cons a (cons b c)) t = zero\nmatched c t = elim c [ cons a (cons b d) ↦ zero | _ ↦ one _ t ]\n\
        first : (c : L N) → Tag (len c) → N\nfirst nil t = zero\nfirst c t = let k = one _ t in search\n";
    with(text, None, |c| {
        for (name, told) in [
            ("name", Some("`c` fits `_`")),
            ("inside", Some("`(cons 0 c)` fits `_`")),
            ("typed", Some("`nil` fits `_`")),
            ("same", Some("`nil` fits `_`")),
            ("forced", Some("`(pick n l)` fits `_`")),
            ("unnamed", None),
            ("hidden", None),
            ("matched", None),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.notes.first().map(|n| what_fits(&n.1)), told, "{name}");
            let note = d.obligations[0].note.as_deref().unwrap_or_default();
            assert!(note.contains("checked in each case"), "{name}: {note}");
        }
        let first = c.decls.last().expect("declared");
        assert_eq!(first.errors[0].kind.name(), "RewriteUndetermined");
        assert_eq!(
            first.notes.first().map(|n| what_fits(&n.1)),
            Some("`c` fits `_`")
        );
    });
}

/// A blank is told also where no comparison waits for it: a record of which one field is decided, and an argument that a family does not read. `alias`: by the name that a pattern gives to an
/// implicit argument. `eta`: a record whose decided field is a function is told whole.
#[test]
fn a_note_says_what_would_fit_a_blank_that_nothing_waits_for() {
    let text = "record Two : Type 0 where\n  one : ℕ\n  two : ℕ\n\
        abbrev By : Two → Type 0\nBy p = Is p.one\n\
        by : (p : Two) → By p → ℕ\nby p h = zero\n\
        field : (p : Two) → By p → ℕ\nfield p h = by _ h\n\
        abbrev Fam : ℕ → ℕ → Type 0\nFam unread c = F c\n\
        axiom made : (unread c : ℕ) → Fam unread c\n\
        unread : (x c : ℕ) → Fam x c\nunread x c = made _ c\n\
        alias : {s : ℕ} (c : ℕ) → Is s → Fam s c\nalias c (is s) = made _ c\n\
        record Fn : Type 0 where\n  at : ℕ → ℕ\n  more : ℕ\n\
        abbrev At : Fn → Type 0\nAt r = (n : ℕ) → Is (r.at n)\n\
        on : (r : Fn) → At r → ℕ\non r h = zero\n\
        eta : (g : ℕ → Fn) → At (g zero) → ℕ\neta g h = on _ h\n";
    with(text, None, |c| {
        let told = ["field", "unread", "alias", "eta"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            d.notes.first().map(|n| what_fits(&n.1).to_string())
        });
        assert_eq!(
            told.map(Option::unwrap_or_default),
            [
                "`p` fits `_`",
                "`x` fits `_`",
                "`s` fits `_`",
                "`(g 0)` fits `_`"
            ]
        );
    });
}

/// A blank under a dimension is told the term that all the faces show, and nothing where they differ.
#[test]
fn a_note_says_what_would_fit_a_blank_that_waits_on_faces() {
    let text = "same : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (a, b) ]\nsame a b = λ i. (_, b)\n\
        differ : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (b, b) ]\ndiffer a b = λ i. (_, b)\n";
    with(text, None, |c| {
        let told = ["same", "differ"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            d.notes.first().map(|n| what_fits(&n.1).to_string())
        });
        assert_eq!(told, [Some("`a` fits `_`".to_string()), None]);
    });
}

/// A blank in a `where`-bound function is refused, with what was tried for it and what would fit.
#[test]
fn a_blank_in_a_where_function_is_told_what_was_tried_and_what_fits() {
    let text = "abbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\
        at : (n : ℕ) → Is (pred n) → ℕ\nat n p = n\n\
        t : (f : ℕ → ℕ) → ((n : ℕ) → Is (pred (f n))) → ℕ\nt f h = go zero\n  where\n    go : ℕ → ℕ\n    go m = at _ (h (suc m))\n";
    with(text, None, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
        let said = t.errors[0].words();
        assert!(said.contains("tried: `pred (?"), "{said}");
        assert_eq!(what_fits(&t.notes[0].1), "`(f (suc m))` fits `_`");
    });
}

/// What is told of a blank leaves out an implicit argument that a written variable tells: in the note, in the blank's type and on a `tried:` line.
#[test]
fn what_is_told_of_a_blank_is_printed_as_one_writes_it() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\ndata Of (b : B) : Type 0 where\n\
        infixl 6 ◌⊕◌\n◌⊕◌ : {A : Type 0} → A → A → B\na ⊕ b = yes\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        fits : (x y : B) → Tag (and (x ⊕ y) y) → B\nfits x y t = left _ _ t\n\
        wants : (b : B) → Of b → B\nwants b u = b\n\
        typed : (x y : B) → B\ntyped x y = wants (x ⊕ y) _\n";
    with(text, None, |c| {
        let said = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let blocks = crate::report::obligations_text(name, &d.obligations, |_| String::new());
            let notes = d.notes.iter().map(|(_, words)| words.clone());
            notes.chain(blocks).collect::<Vec<_>>().join("\n")
        };
        let fits = said("fits");
        assert!(fits.contains("`(x ⊕ y)` fits `_`"), "{fits}");
        assert!(fits.contains("≟ `and (x ⊕ y) y`"), "{fits}");
        let typed = said("typed");
        assert!(typed.contains("a term of type `Of (x ⊕ y)`"), "{typed}");
    });
}

/// A blank under a λ that is applied to terms which are no variables, also beside a variable that stands twice and that a hypothesis names: the other side is told. In `later` only a guess frees the other side of the variable that stands twice. In `wrong` the two ends want two terms; in `part` the other side has its type only at `suc n`.
#[test]
fn a_note_says_what_would_fit_a_blank_that_is_applied_to_a_term() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data Two (a b : N) : Type 0 where\n\
        axiom carry : (F : N → Type 0) (x y : N) → F x → F y\n\
        fits : (k n m : N) → Two (suc k) (suc n) → Two (suc k) (suc m)\nfits k n m = carry (λ x. Two _ x) (suc n) (suc m)\n\
        axiom at_two : (F : N → N → Type 0) (x y : N) → F x y → N\n\
        twice : (k n m : N) → Two n m → Two k n → N\ntwice k n m e u = at_two (λ x y. Two _ x) n (suc m) u\n\
        abbrev plus : N → N → N\nplus zero b = b\nplus (suc a) b = suc (plus a b)\n\
        axiom sum : (a b : N) → Two (plus a b) zero → N\naxiom at_one : (F : N → Type 0) (x : N) → F x → N\n\
        later : (k l n : N) → ((a : N) → Two (suc a) n) → Two (plus k l) zero → N\n\
        later k l n u v = let a : N = _ in plus (at_one (λ x. Two _ x) n (u a)) (sum a _ v)\n\
        abbrev T : N → Type 0\nT zero = N\nT (suc n) = N × N\n\
        axiom at : (F : (x : N) → T x → Type 0) (x : N) → ((p : T x × N) → F x p.0) → N\n\
        part : (n : N) → ((p : (N × N) × N) → Two p.0.0 zero) → N\npart n w = at (λ x y. Two _ zero) (suc n) w\n\
        wrong : (k n m : N) → Two k (suc n) → Two n (suc m)\nwrong k n m = carry (λ x. Two _ x) (suc n) (suc m)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let first = |words: &String| what_fits(words).to_string();
            d.notes.iter().map(|(_, words)| first(words)).collect()
        };
        assert_eq!(told("fits"), ["`(N.suc k)` fits `_`"]);
        assert_eq!(told("twice"), ["`k` fits `_`"]);
        assert_eq!(told("later")[1], "`(N.suc k)` fits `_`");
        assert!(told("wrong").is_empty() && told("part").is_empty());
    });
}

/// A tuple pattern has made the blank a product, and its second component stays open: the whole blank is told, where it stands.
#[test]
fn a_note_says_what_would_fit_a_blank_that_a_pattern_took_apart() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\ndata B : Type 0 where\n  yes no : B\n\
        axiom app : {A : Type 0} → (A → N) → A → N\n\
        left_out : N\nleft_out = app (λ (x, y). suc x) (zero, yes)\n\
        written : N\nwritten = let f : _ → N = λ (x, y). suc x in f (zero, yes)\n";
    with(text, None, |c| {
        for (name, what) in [
            ("left_out", "the implicit argument {A} of `app`"),
            ("written", "`_`"),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let words = format!("`(N × B)` fits {what}");
            assert!(d.notes.iter().any(|(_, it)| it.starts_with(&words)));
        }
    });
}

/// A tactic is refused since its goal names a blank that is open. The trial run guesses before that, and the notes tell the blanks, not the tactic's term. In `wrong` the tactic fails under the guess.
