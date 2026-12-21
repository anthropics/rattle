// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clause compiler end to end (spec §6 through the kernel's front door): functions written
//! by clauses elaborate to eliminators, are admitted by the kernel, and compute.

use super::{
    HONEST_AND_LIAR, KERNEL_ONLY_FACE, KERNEL_ONLY_ID, KERNEL_ONLY_PRE, KERNELS_KIND, KERNELS_WORDS,
};
use crate::session::check_file;

fn nf(src: &str, name: &str) -> String {
    let (src, name) = (src.to_string(), name.to_string());
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        c.normal_form(&name).unwrap_or_else(|e| {
            panic!(
                "{name} not admitted ({e}): {:#?}",
                c.decls
                    .iter()
                    .filter(|d| !d.errors.is_empty())
                    .collect::<Vec<_>>()
            )
        })
    })
}

#[test]
fn where_blocks_are_lifted_at_the_leaf() {
    // spec §4.12: a `where`-bound function is elaborated at its clause's leaf and admitted ahead
    // of the declaration as `<decl>.@where.<name>`; a hole in its body lists the clause's pattern
    // variables; its own structural recursion is by the ordinary rule, an error located in the block
    let src = format!(
        "{NAT}{VEC}abbrev vlast : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A\nvlast {{A}} (cons x xs) = go x xs where\n  go : {{k : ℕ}} → A → Vec A k → A\n  go x nil = x\n  go x (cons y ys) = go y ys\n\nabbrev two : ℕ\ntwo = vlast (cons zero (cons (suc zero) (cons (suc (suc zero)) nil)))\n"
    );
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    let (aux, status) = antt_terms::with_large_stack({
        let src = src.clone();
        move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "vlast").expect("vlast");
            (
                d.auxiliary
                    .iter()
                    .map(|a| a.name.to_string())
                    .collect::<Vec<_>>(),
                format!("{:?}", d.status),
            )
        }
    });
    assert_eq!(status, "Admitted");
    assert_eq!(aux, vec![super::own("vlast.@where.go")]);
    // a hole in a where body: the clause's variables, then the helper's own
    let held = src.replace("  go x nil = x\n", "  go x nil = {! !}\n");
    assert_ne!(held, src);
    let ctx = antt_terms::with_large_stack(move |_| {
        let c = check_file(&held, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "vlast").expect("vlast");
        assert_eq!(d.errors.len(), 0, "{:?}", d.errors);
        d.goals[0].context_text()
    });
    assert!(
        ctx.contains("x' : A") && ctx.contains("\nxs : Vec A ") && ctx.ends_with("\nx : A"),
        "{ctx}"
    );
    // the helper's own recursion is structural by the ordinary rule; a call no split expresses
    // is refused at the call, inside the block
    let bad = src.replace(
        "  go x (cons y ys) = go y ys\n",
        "  go x (cons y ys) = go x (cons y ys)\n",
    );
    let (kind, _msg) = first_error(&bad, "vlast");
    assert_eq!(kind, "NotStructural");
    // two clauses each with a helper of the same name: the second is `<decl>.@where.<name>.@again-2`
    let src2 = format!(
        "{NAT}abbrev f : ℕ → ℕ\nf zero = h where\n  h : ℕ\n  h = zero\nf (suc n) = h where\n  h : ℕ\n  h = suc n\n"
    );
    let aux = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src2, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(format!("{:?}", d.status), "Admitted", "{:?}", d.errors);
        d.auxiliary
            .iter()
            .map(|a| a.name.to_string())
            .collect::<Vec<_>>()
    });
    assert_eq!(
        aux,
        vec![super::own("f.@where.h"), super::own("f.@where.h.@again-2")]
    );
}

/// The cases of an `elim [ … ]` with no scrutinee are read as clauses at the declaration's end, after every branch of the disjunction has lifted
/// the block's functions for itself. The other branch's function takes a proof of a face that does not hold where the case stands.
#[test]
fn a_case_of_a_bare_elim_calls_the_where_function_of_its_own_branch() {
    let computed = |faces: &str, call: &str, block: &str| {
        let src = format!(
            "{NAT}abbrev outer : (i j : 𝕀) → {faces}ℕ → ℕ\nouter i j n = {call}\n  where\n{block}\nabbrev at : ℕ\nat = outer 1 0 (suc zero)\n"
        );
        nf(&src, "at")
    };
    let sibling =
        "  h : ℕ → ℕ\n  h x = suc x\n  f : ℕ → ℕ\n  f = elim [ zero ↦ h n | suc m ↦ h m ]\n";
    let its_own = "  f : ℕ → ℕ → ℕ\n  f t = elim [ zero ↦ go zero | suc (m → h) ↦ h ]\n    where\n    go : ℕ → ℕ\n    go zero = t\n    go (suc k) = t\n";
    for faces in [
        "[ i = 1 ∨ j = 0 ] → ",
        "[ i = 0 ∨ i = 1 ] → [ j = 0 ∨ j = 1 ] → ",
    ] {
        assert_eq!(computed(faces, "f n", sibling), "suc zero", "{faces}");
        assert_eq!(computed(faces, "f n n", its_own), "suc zero", "{faces}");
    }
}

/// In a declaration that writes an `unfold … in`, here in its signature, the clauses of a function that matches are read at the declaration's end too.
#[test]
fn a_clause_that_is_read_after_every_branch_calls_the_where_function_of_its_own_branch() {
    let src = format!(
        "{NAT}g : ℕ\ng = zero\n\ndata Is : ℕ → Type 0 where\n  is : Is zero\n\n\
         abbrev outer : (i j : 𝕀) → (unfold g in Is g) → [ i = 1 ∨ j = 0 ] → ℕ → ℕ\nouter i j u n = f n\n  where\n  \
         h : ℕ → ℕ\n  h x = x\n  f : ℕ → ℕ\n  f zero = h zero\n  f (suc m) = zero\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "outer").expect("outer");
        assert_eq!(format!("{:?}", d.status), "Admitted", "{:?}", d.errors);
    });
}

#[test]
fn a_where_functions_type_names_earlier_siblings_as_its_body_does() {
    // spec §4.12 "where": the admitted TYPE of a lifted function keeps an
    // earlier function of its block as the reference `<decl>.@where.g …` — the spelling its body
    // and every use have — instead of that function's unfolding, so the kernel's same-head
    // comparison of the type with a use never has to normalize both (with the sibling inlined
    // in the type only, the translated cubical library's `Iso` records built from
    // four helpers pay ≈1 M conversion steps per proof field)
    let src = format!(
        "{NAT}abbrev Holds : (ℕ → ℕ) → Type 0\nHolds f = ℕ\n\nabbrev w : ℕ → ℕ\nw n = h where\n  g : ℕ → ℕ\n  g m = suc m\n  h : Holds g\n  h = g n\n\nabbrev one : ℕ\none = w zero\n"
    );
    assert_eq!(nf(&src, "one"), "suc zero");
    let (tys, bodies) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "w").expect("w");
        assert_eq!(format!("{:?}", d.status), "Admitted", "{:?}", d.errors);
        (
            d.auxiliary
                .iter()
                .map(|a| (a.name.to_string(), a.ty.to_string()))
                .collect::<Vec<_>>(),
            d.auxiliary
                .iter()
                .map(|a| a.body.to_string())
                .collect::<Vec<_>>(),
        )
    });
    assert_eq!(tys.len(), 2, "{tys:?}");
    assert_eq!(tys[0].0, super::own("w.@where.g"));
    assert_eq!(tys[1].0, super::own("w.@where.h"));
    // h's type and body both name g by its lifted definition, applied to the clause's variable
    assert!(
        tys[1].1.contains("w.@where.g") && !tys[1].1.contains("suc"),
        "h's admitted type: {}",
        tys[1].1
    );
    assert!(bodies[1].contains("w.@where.g"), "h's body: {}", bodies[1]);
}

#[test]
fn tuple_patterns_take_the_argument_apart_before_the_leaf() {
    // matches §8.1 as built: `swap (a , b)` takes the argument apart into component variables (the
    // `×` type's eliminator, by its η); a hole there lists the components and not the argument;
    // the confirmation reads the tuple back as the record of them
    let src = format!(
        "{NAT}abbrev swap : ℕ × ℕ → ℕ × ℕ\nswap (a , b) = (b , a)\nabbrev two : ℕ\ntwo = (swap (zero , suc (suc zero))).0\n"
    );
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    let held = src.replace("= (b , a)", "= {! !}");
    let ctx = antt_terms::with_large_stack(move |_| {
        let c = check_file(&held, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "swap").expect("swap");
        assert_eq!(d.errors.len(), 0, "{:?}", d.errors);
        d.goals[0].context_text()
    });
    assert_eq!(ctx, "a : ℕ\nb : ℕ");
    // a dependent elimination through the pair: the goal is restated over the components, so
    // each case is checked at its own tuple (`P (true , false)`), and the definition computes
    let dep = format!(
        "{NAT}abbrev P : Bool × Bool → Type 0\nP (true , _) = ℕ\nP (false , _) = Bool\nabbrev d : (p : Bool × Bool) → P p\nd (true , b) = zero\nd (false , b) = b\nabbrev x : ℕ\nx = d (true , false)\nabbrev y : Bool\ny = d (false , true)\n"
    );
    assert_eq!(nf(&dep, "x"), "zero");
    assert_eq!(nf(&dep, "y"), "true");
    // recursion through a component, its sibling varied (the components of an argument are
    // arguments: `f` on the pair is its curried self)
    let rec = format!(
        "{NAT}abbrev f : ℕ × ℕ → ℕ\nf (zero , n) = n\nf (suc m , n) = f (m , suc n)\nabbrev five : ℕ\nfive = f (suc (suc zero) , suc (suc (suc zero)))\n"
    );
    assert_eq!(nf(&rec, "five"), "suc (suc (suc (suc (suc zero))))");
    // arity is exact
    let bad = format!("{NAT}abbrev f : ℕ × ℕ → ℕ\nf (a , b , c) = a\n");
    let (kind, _msg) = first_error(&bad, "f");
    assert_eq!(kind, "TypeMismatch");
}

fn first_error(src: &str, name: &str) -> (String, String) {
    let (src, name) = (src.to_string(), name.to_string());
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c
            .decls
            .iter()
            .find(|d| d.name == name)
            .unwrap_or_else(|| panic!("no declaration {name}"));
        let e = d.errors.first().unwrap_or_else(|| {
            panic!(
                "{name} has no error: {:?}, {} goal(s), obligations {:?}",
                d.status,
                d.goals.len(),
                (d.obligations.iter().map(|o| &o.ty.glued)).collect::<Vec<_>>()
            )
        });
        (e.kind.name(), e.words().into_owned())
    })
}

/// `name` has no error and is not admitted: what it leaves open is told as obligations. Gives the edit that decides each: `g {n = ▢}` for an implicit argument that is
/// left out, `▢` for a `_`.
fn left_open(src: &str, name: &str) -> Vec<String> {
    let (src, name) = (src.to_string(), name.to_string());
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == name))
            .unwrap_or_else(|| panic!("no declaration {name}"));
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        assert_eq!(d.status, crate::session::Status::Unsolved, "{name}");
        (d.obligations.iter())
            .map(|o| (o.decided_by.first()).map_or(String::new(), |e| e.edit.clone()))
            .collect()
    })
}

/// A refusal that shows a variable which the text does not name says so, as a goal's context does, in words and as data.
/// `all`: the signature's implicit `A`, which the clause passes over. With `A` bound on the left, as the words advise, the refusal says no such thing,
/// and its two types paste back: `pasted` is admitted. `quiet`: a variable that stands only in an implicit argument that the text leaves out is not
/// shown, and is not told of.
#[test]
fn a_refusal_says_which_of_the_variables_that_it_shows_the_text_does_not_name() {
    const PRE: &str = "data Bool : Type 0 where\n  true false : Bool\n\ninfixr 20 ◌∷◌\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\n";
    const SIG: &str = "all : {A : Type 0} → (A → Bool) → List A → Bool\nall p [] = true\n";
    let refusal = |text: &str, name: &str| {
        let c = check_file(&format!("{PRE}{text}"), antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"));
        let e = d
            .errors
            .first()
            .unwrap_or_else(|| panic!("{name} has no error"));
        let named: Vec<String> = (e.related.iter())
            .filter_map(|r| match r {
                crate::elab::error::Related::NotInScope { name } => Some(name.clone()),
                _ => None,
            })
            .collect();
        // (the same in the finding's reason, for a caller in Rust: `crate::matter::reason`)
        if let Some(crate::matter::Matter::TypeMismatch(found)) = e.message.matter() {
            use crate::matter::reason::{Clause, Unnamed};
            let crate::matter::type_mismatch::Finding::OfATerm { reason, .. } = &**found else {
                panic!("{found:?}")
            };
            let as_data: Vec<&str> = (reason.0.iter())
                .filter_map(|clause| match clause {
                    Clause::NotInScope { variables } => Some(variables),
                    _ => None,
                })
                .flatten()
                .map(|one| match one {
                    Unnamed::Variable { shown_as } => shown_as.spelled(),
                    other => panic!("{other:?}"),
                })
                .collect();
            assert_eq!(as_data, named);
        } else {
            // (the plain mismatch is converted: it must not pass here unlooked at)
            assert!(
                !e.words().contains("expected type `"),
                "no matter: {}",
                e.words()
            );
        }
        (e.words().into_owned(), named)
    };
    // (a recursive call is read as any application is, docs/elaborator/matches/ §13.6: its own `{A}` is still open where its first argument is read, and is shown so, and explained.)
    let (said, named) = refusal(&format!("{SIG}all p (a ∷ l) = all a l\n"), "all");
    assert!(
        said.contains("expected type `?0 a l p → Bool`, but this has type `A` — here `?0` is the implicit argument {A} of `all`"),
        "{said}"
    );
    assert!(
        said.contains("`A` is not in scope here, so what is shown does not paste back as it stands; if its clause passes it over on the left, as `_` or an implicit argument, name it there first: `{name = …}`"),
        "{said}"
    );
    assert_eq!(named, ["A"]);
    let (said, named) = refusal(&format!("{SIG}all {{A = A}} p (a ∷ l) = all a l\n"), "all");
    assert!(
        said.contains("expected type `?0 A a l p → Bool`, but this has type `A`"),
        "{said}"
    );
    assert!(!said.contains("not in scope"), "{said}");
    assert_eq!(named, [""; 0]);
    // (with the call's implicit written too, the two types are the text's own)
    let (said, named) = refusal(
        &format!("{SIG}all {{A = A}} p (a ∷ l) = all {{A = A}} a l\n"),
        "all",
    );
    assert!(
        said.contains("expected type `A → Bool`, but this has type `A`"),
        "{said}"
    );
    assert!(!said.contains("not in scope"), "{said}");
    assert_eq!(named, [""; 0]);
    nf(
        &format!(
            "{PRE}pasted : {{A : Type 0}} → (A → Bool) → List A → Bool\npasted p [] = true\npasted {{A = A}} p (a ∷ l) = let f : A → Bool = p in let x : A = a in f x\n"
        ),
        "pasted",
    );
    let (said, named) = refusal(
        "quiet : {A : Type 0} → List A → Bool → List Bool\nquiet l b = b\n",
        "quiet",
    );
    assert!(
        said.contains("expected type `List Bool`, but this has type `Bool`"),
        "{said}"
    );
    assert_eq!(named, [""; 0], "{said}");
    // (a refusal that prints one term says it too)
    let (said, named) = refusal("one : {A : Type 0} → A → Bool\none a = a true\n", "one");
    assert!(said.contains("`A` is not in scope here, "), "{said}");
    assert_eq!(named, ["A"]);
    // A path constructor's case at a fixed index is refused at a face, and the refusal shows the case by the clause's own names. The text does name those, so nothing is said, nor of a field that the clause leaves as `_`.
    const PATHS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vc : ℕ → Type 0 where\n  vc : (n : ℕ) → Vc n\n\n\
                         data T : ℕ → Type 0 where\n  ct : (n : ℕ) → T n\n  pt : (n : ℕ) (v : Vc n) (i : 𝕀) → T n [ i = 0 ↦ ct n | i = 1 ↦ ct n ]\n\n";
    let (said, named) = refusal(
        &format!(
            "{PATHS}abbrev written : T (suc zero) → ℕ\nwritten (ct n) = suc zero\nwritten (pt m u i) = zero\n"
        ),
        "written",
    );
    let shows = |said: &str, name: &str| {
        said.split(|c: char| !c.is_alphanumeric() && c != '\'')
            .any(|word| word == name)
    };
    assert!(shows(&said, "m") && shows(&said, "u"), "{said}");
    assert_eq!(named, [""; 0], "{said}");
    let (said, named) = refusal(
        &format!(
            "{PATHS}abbrev blank : T (suc zero) → ℕ\nblank (ct n) = suc zero\nblank (pt _ _ i) = zero\n"
        ),
        "blank",
    );
    assert_eq!(named, [""; 0], "{said}");
}

/// A clause or a case that does not hold by computation is told by its number and its two sides. (No text is known to draw the refusal: a hook says that the sides differ.)
#[test]
fn a_clause_that_does_not_hold_is_told_by_its_sides() {
    for u in [
        "u zero = Type 0 → Type 0\nu (suc n) = u n",
        "u n = elim n [ zero ↦ Type 0 → Type 0 | suc zero ↦ Type 0 | suc (suc k) ↦ Type 0 ]",
    ] {
        let src = format!("{NAT}abbrev u : ℕ → Type 1\n{u}\n");
        let words = antt_terms::with_large_stack(move |stack| {
            crate::session::hooks::SPOIL_THE_CLAUSES_OF.set(Some("u".to_string()));
            let c = check_file(&src, stack);
            crate::session::hooks::SPOIL_THE_CLAUSES_OF.set(None);
            let e = &c
                .decls
                .iter()
                .find(|d| d.name == "u")
                .expect("declared")
                .errors[0];
            assert_eq!(e.kind.name(), "ClauseNotConfirmed", "{}", e.words());
            e.words().into_owned()
        });
        assert!(
            words.contains("clause 1 does not hold by computation")
                && words.contains("`Type 0 → Type 0`"),
            "{words}"
        );
    }
}

/// A call of a sibling in a `mutual` block of functions names an implicit argument that comes after the positions that the clauses
/// introduce (for a function's call of itself: `accept/clauses/ARecursiveCallNamesAnImplicitPastTheClausesPatterns`).
///
/// This is no accept fixture, because the old kernel's omitted-arguments oracle test cannot take it: a block's motives and methods are
/// auxiliary definitions numbered by metavariable, deleting the two written arguments moves the numbers by two, and the oracle pairs
/// auxiliaries by number, so it sets a method against a motive. Part of what the oracle asks is asked here instead: with the written
/// arguments deleted the block is admitted too, and computes the same. (The oracle compares every definition's type and body.)
#[test]
fn a_sibling_call_names_an_implicit_past_the_clauses_patterns() {
    let src = format!(
        "{NAT}data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\
         mutual\n  data E : Type 0 where\n    e0 : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\
         abbrev mutual\n  fe : E → {{m : ℕ}} → {{k : ℕ}} → Px m → Px k → ℕ\n  fe e0 {{m = b}} = λ q r. b\n  \
         fe (es o) {{m = b}} = λ q r. suc (fo o {{k = zero}} q (px zero))\n  \
         fo : O → {{m : ℕ}} → {{k : ℕ}} → Px m → Px k → ℕ\n  fo (os e) {{m = b}} = λ q r. suc (fe e {{k = zero}} q (px zero))\n\
         abbrev t : ℕ\nt = fe (es (os e0)) (px (suc zero)) (px zero)\n"
    );
    assert_eq!(nf(&src, "t"), "suc (suc (suc zero))");
    let deleted = src.replace(" {k = zero}", "");
    assert_ne!(deleted, src);
    assert_eq!(nf(&deleted, "t"), "suc (suc (suc zero))");
    // a name that the sibling lacks is refused by the ordinary application
    let absent = src.replacen("{k = zero}", "{z = zero}", 1);
    assert_ne!(absent, src);
    let (kind, words) = first_error(&absent, "fe");
    assert_eq!(kind, "TypeMismatch");
    assert!(
        words.contains("no implicit argument `z` is expected here"),
        "{words}"
    );
    // an EXPLICIT argument of the sibling that bears the name is not meant
    let explicit = format!(
        "{NAT}mutual\n  data E : Type 0 where\n    e0 : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\
         abbrev mutual\n  fe : E → (k : ℕ) → ℕ\n  fe e0 k = k\n  fe (es o) k = suc (fo o {{k = k}})\n  \
         fo : O → (k : ℕ) → ℕ\n  fo (os e) k = suc (fe e k)\n"
    );
    let (kind, words) = first_error(&explicit, "fe");
    assert_eq!(kind, "TypeMismatch");
    assert!(
        words.contains("`{k = …}`: no implicit argument `k` is expected here"),
        "{words}"
    );
}

/// The message with which `name` is refused for an index equation that cannot be solved: a clause's, or a case's of an
/// `elim [ … ]` that stands for the function's next argument. (Any other `elim`'s case takes the equation, with a note.)
fn refusal_at_an_index_equation(c: &crate::session::Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert_eq!(d.status, crate::session::Status::Rejected, "{name}");
    let e = d.errors.first().expect(name);
    assert_eq!(
        e.kind.name(),
        "IndexEquationNotSolved",
        "{name}: {}",
        e.message.finding()
    );
    e.message.finding()
}

const NAT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool
";

#[test]
fn a_memo_functions_hypothesis_free_clauses_confirm_by_read_back() {
    // matches §13's read-back shortcut forces the left side through a memo node's `Y.rec_below` (matches §11.7),
    // so a hypothesis-free clause reads back as its case and matches its body instead of reading
    // back every method and falling to conversion: pinned under ×1.5 of the one-deep twin's steps
    fn src(deep: bool) -> String {
        let mut s = format!("{NAT}abbrev f : ℕ → ℕ → ℕ\nf zero acc = acc\n");
        let mut pat = String::from("zero");
        let mut rhs = String::from("acc");
        for _ in 1..6 {
            pat = format!("suc ({pat})");
            rhs = format!("suc ({rhs})");
            s += &format!("f ({pat}) acc = {rhs}\n");
        }
        // under `suc⁶ n`: the call on `n` is six constructors deep (the memo), the call on
        // `suc⁵ n` one deep (the ordinary hypothesis)
        let arg = if deep {
            "n"
        } else {
            "(suc (suc (suc (suc (suc n)))))"
        };
        s += &format!("f (suc (suc (suc (suc (suc (suc n)))))) acc = f {arg} (suc acc)\n");
        s += "abbrev seven : ℕ\nseven = suc (suc (suc (suc (suc (suc (suc zero))))))\nabbrev r : ℕ\nr = f seven zero\n";
        s
    }
    assert_eq!(nf(&src(true), "r"), "suc (suc zero)");
    assert_eq!(
        nf(&src(false), "r"),
        "suc (suc (suc (suc (suc (suc (suc zero))))))"
    );
    let steps = |deep: bool| {
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src(deep), antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
            d.steps.elaboration
        })
    };
    let (memo, hyp) = (steps(true), steps(false));
    assert!(
        memo * 10 < hyp * 27,
        "the memo function took {memo} elaboration steps, its one-deep twin {hyp}: past ×2.7 (its step is a definition of its own), matches §13's read-back shortcut has likely stopped matching the memo function's hypothesis-free clauses"
    );
}

#[test]
fn a_deep_call_may_write_a_sub_tuple_whole() {
    // where a pattern has a tuple, a recursive call may write a term for the whole of it (matches §8.1), also two deep at another
    // component, and where this clause has a constructor in the sub-tuple that is matched further down. A term that is ill typed there is
    // told as what it is
    for (deep, refused) in [
        (
            "tg ((a , b) , suc (suc n)) = tg ((_ 0) , n)",
            Some("CannotInfer"),
        ),
        (
            "tg ((a , b) , suc (suc n)) = tg ((a , b , a) , n)",
            Some("TypeMismatch"),
        ),
        (
            "tg ((zero , b) , suc (suc n)) = b\ntg ((suc a , b) , suc (suc n)) = tg (swap (a , b) , n)",
            None,
        ),
    ] {
        let src = format!(
            "{NAT}abbrev swap : ℕ × ℕ → ℕ × ℕ\nswap (a , b) = (b , a)\nabbrev tg : (ℕ × ℕ) × ℕ → ℕ\n\
             tg ((a , b) , zero) = a\ntg ((a , b) , suc zero) = b\n{deep}\n"
        );
        match refused {
            Some(kind) => assert_eq!(first_error(&src, "tg").0, kind, "{deep}"),
            None => {
                nf(&src, "tg");
            }
        }
    }
}

#[test]
fn clauses_whose_result_is_a_pretype_are_refused() {
    let refused = |goal: &str, binders: &str| {
        let src = format!(
            "{NAT}abbrev f : ℕ → ℕ → {goal}\nf zero = λ x {binders}. x\nf (suc n) = λ x {binders}. x\n"
        );
        first_error(&src, "f")
    };
    // with `x j` bound on the left the goal would be the subtype, which no match can have for its result
    let (kind, said) = refused("𝕀 → ℕ [ ]", "j");
    assert_eq!(kind, "ExpectedType", "{said}");
    assert!(
        said.contains("a match cannot have the result type `ℕ [ ]`: it is a pretype"),
        "{said}"
    );
}

#[test]
fn a_call_two_deep_repeats_a_tuple_that_the_matched_types_parameter_names() {
    // the call descends two deep on the last argument and repeats the first: h ((2 , 5) , 2) 2 = suc (h ((2 , 5) , 2) 0) = suc 2
    let src = |pair: &str, blank: &str| {
        format!(
            "{NAT}abbrev keep : ℕ × ℕ → ℕ × ℕ\nkeep (a , b) = (a , b)\n\
             data Box (k : ℕ) : Type 0 where\n  bz : Box k\n  bs : Box k → Box k\n\
             abbrev h : (t : (p : ℕ × ℕ) × Box p.0) → Box t.0.0 → ℕ\nh ((a , b) , bz) w = a\nh ((a , b) , bs bz) w = b\n\
             h ((a , b) , bs (bs x)) bz = a\nh ((a , b) , bs (bs x)) (bs bz) = b\n\
             h ((a , b) , bs (bs x)) (bs (bs w)) = suc (h ({pair} , bs {blank}) w)\n\
             abbrev r : ℕ\nr = h ((suc (suc zero) , suc (suc (suc (suc (suc zero))))) , bs (bs bz)) (bs (bs bz))\n"
        )
    };
    // `a` is the matched type's parameter, and the call writes at it a term that only converts with it: refused, whatever stands for the blank
    assert_eq!(
        first_error(&src("keep (a , b)", "_"), "h").0,
        "NotStructural"
    );
    assert_eq!(
        first_error(&src("keep (a , b)", "(bs x)"), "h").0,
        "NotStructural"
    );
    assert_eq!(nf(&src("(a , b)", "(bs x)"), "r"), "suc (suc (suc zero))");
}

#[test]
fn non_recursive_clauses_lower_to_an_eliminator_and_compute() {
    let src = format!(
        "{NAT}
abbrev not : Bool → Bool
not true = false
not false = true

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev a : Bool
a = not (not true)

abbrev b : ℕ
b = pred (suc (suc zero))
"
    );
    assert_eq!(nf(&src, "a"), "true");
    assert_eq!(nf(&src, "b"), "suc zero");
}

#[test]
fn clause_errors_reach_the_session() {
    let src = format!("{NAT}\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (m , n) = n\n");
    let (kind, _) = first_error(&src, "pred");
    assert_eq!(kind, "NotExactSplit");
}

#[test]
fn structural_recursion_computes() {
    let src = format!(
        "{NAT}
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev two : ℕ
two = suc (suc zero)

abbrev four : ℕ
four = two + two

infix 5 ◌≤?◌
abbrev ◌≤?◌ : ℕ → ℕ → Bool
zero ≤? n = true
suc m ≤? zero = false
suc m ≤? suc n = m ≤? n

abbrev yes : Bool
yes = two ≤? four

abbrev no : Bool
no = four ≤? two

-- the column-2-first example: f m n is the second argument's hypothesis with the first varied
abbrev f : ℕ → ℕ → ℕ
f x zero = x
f zero (suc n) = n
f (suc m) (suc n) = f m n

abbrev v : ℕ
v = f four two

-- the outer hypothesis reached through the inner split's refinement
abbrev deep : ℕ → ℕ
deep zero = zero
deep (suc zero) = suc zero
deep (suc (suc n)) = suc (deep (suc n))

abbrev d : ℕ
d = deep four
"
    );
    assert_eq!(nf(&src, "four"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "yes"), "true");
    assert_eq!(nf(&src, "no"), "false");
    assert_eq!(nf(&src, "v"), "suc (suc zero)");
    assert_eq!(nf(&src, "d"), "suc (suc (suc (suc zero)))");
}

/// The recursion goes by the argument on which every recursive call descends, wherever it stands (matches §11.3).
#[test]
fn the_argument_every_call_decreases_on_is_split_first() {
    // recursion on the second argument while the first, a recursive type's, varies by a function
    let src = format!(
        "{NAT}
data Fin : ℕ → Type 0 where
  fzero : {{n : ℕ}} → Fin (suc n)
  fsuc : {{n : ℕ}} → Fin n → Fin (suc n)
data Tl : ℕ → Type 0 where
  tnil : Tl zero
  tcons : {{n : ℕ}} → ℕ → Tl n → Tl (suc n)

abbrev bump : {{n : ℕ}} → Tl n → Tl n
bump tnil = tnil
bump (tcons t T) = tcons (suc t) (bump T)

abbrev proj : {{n : ℕ}} → Tl n → Fin n → ℕ
proj tnil j = elim j [ ]
proj (tcons t T) fzero = t
proj (tcons t T) (fsuc j) = proj (bump T) j

abbrev p : ℕ
p = proj (tcons zero (tcons zero (tcons zero tnil))) (fsuc (fsuc fzero))

-- the recursive clause still holds by computation
abbrev c2 : {{n : ℕ}} (t : ℕ) (T : Tl n) (j : Fin n) → Id ℕ (proj (tcons t T) (fsuc j)) (proj (bump T) j)
c2 t T j = refl

abbrev q : Id ℕ p p
q = c2 zero (tcons zero (tcons zero tnil)) (fsuc fzero)
"
    );
    assert_eq!(nf(&src, "p"), "suc (suc zero)");
    assert_eq!(nf(&src, "q"), "refl");
    // a hole in another clause does not send the user back to "not structural"
    let holed = src.replace("proj (tcons t T) fzero = t", "proj (tcons t T) fzero = ?");
    assert_ne!(holed, src);
    let errors_of_proj = antt_terms::with_large_stack(move |_| {
        let c = check_file(&holed, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "proj").expect("proj");
        d.errors.iter().map(|e| e.kind.name()).collect::<Vec<_>>()
    });
    assert!(errors_of_proj.is_empty(), "{errors_of_proj:?}");
    // a blank that nothing written decides, at the argument that varies: it is left open
    let src = format!(
        "{NAT}
abbrev g : ℕ → ℕ
g n = n
abbrev u : ℕ → ℕ → ℕ
u zero zero = zero
u zero (suc m) = suc (u _ m)
u (suc n) zero = zero
u (suc n) (suc m) = u (g n) m
"
    );
    assert_eq!(left_open(&src, "u"), ["▢"]);
    // no argument every call decreases on: still refused
    let src = format!(
        "{NAT}
abbrev bad : ℕ → ℕ → ℕ
bad zero zero = zero
bad zero (suc m) = bad (suc zero) m
bad (suc n) zero = bad n (suc zero)
bad (suc n) (suc m) = zero
"
    );
    let (kind, msg) = first_error(&src, "bad");
    assert_eq!(kind, "NotStructural", "{msg}");
}

/// A recursive call that is wrong at an argument whose pattern holds ANOTHER argument's field, which the match's index equations put
/// there (`y` is `suc j` in the case of `e1 j`), is the user's mistake, and the refusal says no more than that. (It went on: "the scan
/// misread this call, a compiler defect: please report this file". The scan had read the call rightly: it looks for a field at the
/// field's own argument, where this call writes `j` itself.)
#[test]
fn a_call_that_is_wrong_at_an_index_is_not_blamed_on_the_call_scan() {
    let src = format!(
        "{NAT}
data E : ℕ → Type 0 where
  e0 : E zero
  e1 : (j : ℕ) → E (suc j)

f : (y : ℕ) → E y → ℕ → ℕ
f y e0 m = zero
f y (e1 j) zero = j
f y (e1 j) (suc m) = f zero (e1 j) m
"
    );
    let (_, msg) = first_error(&src, "f");
    assert!(
        msg.contains("but the expected type `E 0` has `0` there"),
        "{msg}"
    );
    assert!(
        !msg.contains("compiler defect") && !msg.contains("misread"),
        "{msg}"
    );
}

/// An `elim` in a clause's right side that goes on splitting the function's arguments keeps the number of its clause among the function's, whatever the number of the case among its
/// own (`LeafInfo::clause`). By that number the run that reads names through knows which clause's calls go through a hypothesis
///. Here the call writes another name for the field, `h` for `g` and `k` for `m`, so that only such a run admits the function; and the two
/// numbers differ: the case's is lower than the clause's in two of the texts and higher in the other two. (With the case's number in the clause's place, each of the four ends in an internal error.)
#[test]
fn a_call_in_a_case_of_a_clauses_elim_is_read_through_by_the_clauses_number() {
    let types = format!(
        "{NAT}
data T : Type 0 where
  lf : T
  nd : (ℕ → T) → T

data D : T → Type 0 where
  dz : D lf
  dn : {{g : ℕ → T}} → ((k : ℕ) → D (g k)) → D (nd g)

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

abbrev tree : T
tree = nd (λ k. nd (λ j. lf))

abbrev over-it : D tree
over-it = dn (λ k. dn (λ j. dz))
"
    );
    const ENDS_BY: &str = "elim [ zero ↦ zero | suc j ↦ j ]";
    // the signature; the clause that ends the recursion; the left side of the clause that calls, and its call; an application, and what it computes to
    for (ty, ends, lhs, call, applied, value) in [
        (
            "(t : T) → D t → ℕ → ℕ",
            "f lf dz",
            "f (nd g) (dn {g = h} d)",
            "f (h zero) (d zero) j",
            "f tree over-it (suc (suc (suc zero)))",
            "suc (suc zero)",
        ),
        (
            "(n : ℕ) → Vec ℕ n → ℕ → ℕ",
            "f zero nil",
            "f (suc m) (cons {n = k} x xs)",
            "f k xs j",
            "f (suc (suc zero)) (cons zero (cons zero nil)) (suc (suc (suc zero)))",
            "suc (suc zero)",
        ),
    ] {
        let (calls, stops) = (format!("suc j ↦ suc ({call})"), "zero ↦ zero");
        for clauses in [
            // (the second clause, its first case)
            format!("{ends} = {ENDS_BY}\n{lhs} = elim [ {calls} | {stops} ]"),
            // (the first clause, its second case)
            format!("{lhs} = elim [ {stops} | {calls} ]\n{ends} = {ENDS_BY}"),
        ] {
            let src =
                format!("{types}\nabbrev f : {ty}\n{clauses}\n\nabbrev it : ℕ\nit = {applied}\n");
            assert_eq!(nf(&src, "it"), value, "{clauses}");
        }
    }
}

#[test]
fn a_call_that_is_no_hypothesis_is_rejected_where_it_is_written() {
    let src = format!(
        "{NAT}\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (n + m)\n"
    );
    let (kind, msg) = first_error(&src, "◌+◌");
    assert_eq!(kind, "NotStructural", "{msg}");
    // a call UP the structure is never a hypothesis (nor the memo's: matches §11.7's course-of-values
    // memo reaches only descendants of the match)
    let src = format!("{NAT}\nabbrev up : ℕ → ℕ\nup zero = zero\nup (suc n) = up (suc (suc n))\n");
    let (kind, msg) = first_error(&src, "up");
    assert_eq!(kind, "NotStructural", "{msg}");
    // two constructors deep IS one, through the memo
    let src = format!(
        "{NAT}\nabbrev half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\nabbrev h : ℕ\nh = half (suc (suc (suc (suc zero))))\n"
    );
    assert_eq!(nf(&src, "h"), "suc (suc zero)");
}

const LIST: &str = "\
infixr 5 ◌∷◌ ◌++◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A
";

#[test]
fn parameterized_types_pin_their_parameters() {
    let src = format!(
        "{NAT}{LIST}
abbrev len : {{A : Type 0}} → List A → ℕ
len [] = zero
len (x ∷ xs) = suc (len xs)

abbrev ◌++◌ : {{A : Type 0}} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev map : (A B : Type 0) → (A → B) → List A → List B
map A B g [] = []
map A B g (x ∷ xs) = g x ∷ map A B g xs

abbrev l1 : List ℕ
l1 = zero ∷ (suc zero ∷ [])

abbrev n : ℕ
n = len {{A = ℕ}} (◌++◌ {{A = ℕ}} l1 l1)

abbrev l2 : List ℕ
l2 = map ℕ ℕ suc l1
"
    );
    assert_eq!(nf(&src, "n"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "l2"), "suc zero ∷ suc (suc zero) ∷ []");
}

#[test]
fn recursive_calls_impossible_cases_and_mixed_sorts() {
    let src = format!(
        "{NAT}
data ⊥ : Type 0 where

-- a call on the field, at the argument its node generalized
infixl 6 ◌+'◌
abbrev ◌+'◌ : ℕ → ℕ → ℕ
zero +' n = n
suc m +' n = suc (m +' n)

-- an argument of an empty type: the case that has no body says so
abbrev never : ⊥ → ℕ → ℕ
never e zero = zero
never e (suc n) = elim e [ ]

-- Bool and ℕ columns; the second column is split first (it is the only all-constructor one)
abbrev pick : Bool → ℕ → ℕ → ℕ
pick b zero d = d
pick true (suc n) d = n
pick false (suc n) d = pick false n (suc d)

abbrev six : ℕ
six = suc (suc zero) +' suc (suc (suc (suc zero)))

abbrev p : ℕ
p = pick false (suc (suc (suc zero))) zero
"
    );
    assert_eq!(nf(&src, "six"), "suc (suc (suc (suc (suc (suc zero)))))");
    assert_eq!(nf(&src, "p"), "suc (suc (suc zero))");
    // never is admitted (its suc case is an absurd clause, on e : ⊥)
    nf(&src, "never");
}

/// A declaration may leave any number of level arguments to inference. This clause leaves 2,800: 700 uses of a name with four level
/// parameters. The check of its written clauses (matches §13) elaborates the body again in the same context, which makes as many more.
#[test]
fn a_declaration_may_leave_thousands_of_level_arguments_to_inference() {
    let body = (0..700).fold("zero".to_string(), |b, _| {
        format!("k4 ({b}) zero zero zero")
    });
    let src = format!(
        "{NAT}abbrev k4 {{a b c d}} : {{A : Type a}} → {{B : Type b}} → {{C : Type c}} → {{D : Type d}} → A → B → C → D → A\nk4 x y z w = x\n\n\
         abbrev f : ℕ → ℕ\nf zero = {body}\nf (suc n) = n\n\nabbrev z : ℕ\nz = f zero\n"
    );
    assert_eq!(nf(&src, "z"), "zero");
}

/// A clause names no induction hypothesis (matches §11.9): `(x → h)` among a clause's patterns is refused, at `h`, in a function,
/// in a `where`-bound function and in a member of a `mutual` block. A case of an `elim` may name one, as before.
#[test]
fn a_clause_that_names_an_induction_hypothesis_is_refused_and_a_case_of_an_elim_that_does_is_not() {
    // (the declaration the error is reported on; the program; the pattern; the name in it)
    let refused = [
        (
            "top",
            format!(
                "{NAT}abbrev top : ℕ → ℕ → ℕ\ntop zero n = n\ntop (suc (m → h)) n = suc (h n)\n"
            ),
            "(m → h)",
            "h",
        ),
        (
            "outer",
            format!(
                "{NAT}abbrev outer : ℕ → ℕ\nouter k = go k\n  where\n    go : ℕ → ℕ\n    go zero = k\n    go (suc (m → hm)) = suc hm\n"
            ),
            "(m → hm)",
            "hm",
        ),
        (
            "sF",
            format!(
                "{NAT}mutual\n  data Tr : Type 0 where\n    nd : Fo → Tr\n  data Fo : Type 0 where\n    fn : Fo\n    fc : Tr → Fo → Fo\n\
                 abbrev mutual\n  sT : Tr → ℕ\n  sT (nd f) = suc (sF f)\n  sF : Fo → ℕ\n  sF fn = zero\n  sF (fc t (f → hf)) = hf\n"
            ),
            "(f → hf)",
            "hf",
        ),
    ];
    for (decl, src, pattern, name) in refused {
        let at = src.find(pattern).expect("written once") + pattern.len() - ")".len() - name.len();
        let (status, kind, span, msg) = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == decl).expect("declared");
            let e = d.errors.first().expect("refused");
            (d.status, e.kind.name(), e.span, e.message.finding())
        });
        assert_eq!(status, crate::session::Status::Rejected, "{decl}");
        assert_eq!(kind, "Scope", "{decl}: {msg}");
        assert_eq!(
            (span.start as usize, span.end as usize),
            (at, at + name.len()),
            "{decl}"
        );
        assert!(
            msg.starts_with("a clause of a function cannot name an induction hypothesis"),
            "{decl}: {msg}"
        );
    }
    // the same pattern in a case: of a bare `elim [ … ]` that is the function's body, of an `elim` on a scrutinee, and of
    // one in the body of a clause that matches; 2 + 1 = 3 by each of the first two, and c 1 2 = 2
    let src = format!(
        "{NAT}abbrev a : ℕ → ℕ → ℕ\na = elim [ zero ↦ λ n. n | suc (m → h) ↦ λ n. suc (h n) ]\n\
         abbrev b : ℕ → ℕ → ℕ\nb k n = elim k [ zero ↦ n | suc (m → h) ↦ suc h ]\n\
         abbrev c : ℕ → ℕ → ℕ\nc zero n = n\nc (suc k) n = elim n [ zero ↦ zero | suc (m → h) ↦ suc h ]\n\
         abbrev va : ℕ\nva = a (suc (suc zero)) (suc zero)\nabbrev vb : ℕ\nvb = b (suc (suc zero)) (suc zero)\n\
         abbrev vc : ℕ\nvc = c (suc zero) (suc (suc zero))\n"
    );
    assert_eq!(nf(&src, "va"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "vb"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "vc"), "suc (suc zero)");
}

/// The rule behind the test above, held on the sources of the core: its rules catch no unwind. Those that do are the driver of a group, what is told after the run, what is derived
/// from a data declaration, the audit, what is found of instances on a machine aside, and the host of a tactic's unifier, which raises it again.
#[test]
fn the_cores_rules_catch_no_unwind() {
    fn catching(dir: &std::path::Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).expect("a source folder") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                catching(&path, out);
            } else if std::fs::read_to_string(&path)
                .is_ok_and(|it| it.contains("catch(") || it.contains("catch_unwind("))
            {
                out.push(
                    path.display()
                        .to_string()
                        .rsplit_once("src/")
                        .expect("under src")
                        .1
                        .to_string(),
                );
            }
        }
    }
    let mut all = Vec::new();
    catching(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../antt-refiner/src"),
        &mut all,
    );
    all.sort();
    assert_eq!(
        all,
        [
            "audit.rs",
            "derived/mod.rs",
            "drive.rs",
            "ends.rs",
            "solver.rs",
            "told.rs"
        ]
    );
}

/// An unwind inside matches §13's check of one declaration is that declaration's internal error, and the rest of
/// the file is still elaborated.
#[test]
fn a_panic_inside_the_clause_check_is_that_declarations_internal_error_and_the_file_goes_on() {
    let src = format!(
        "{NAT}\nabbrev not : Bool → Bool\nnot true = false\nnot false = true\n\nabbrev also : Bool → Bool\nalso true = true\nalso false = false\n"
    );
    let (kind, msg, also_ok) = antt_terms::with_large_stack(move |_| {
        crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(Some((
            "not".to_string(),
            crate::session::hooks::UnwindKind::Panic,
        )));
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(None);
        let d = c.decls.iter().find(|d| d.name == "not").expect("not");
        let e = d.errors.first().expect("rejected").clone();
        let also = c.decls.iter().find(|d| d.name == "also").expect("also");
        (e.kind.name(), e.message.finding(), also.errors.is_empty())
    });
    assert_eq!(kind, "Internal", "{msg}");
    assert!(msg.contains("(test hook)"), "{msg}");
    assert!(
        also_ok,
        "the declaration after the one whose check unwound is still admitted"
    );
}

/// The file's verdict is `rejected:elaborator-bug` when an antt bug is the only error in it: the
/// declarations skipped for using the one antt failed on (directly, or through another skipped
/// one) and a mutual block's other members keep it; a type error anywhere makes it the user's.
#[test]
fn a_file_stopped_only_by_an_antt_bug_reads_rejected_elaborator_bug() {
    use crate::session::{Status, Verdict};
    let base = format!(
        "{NAT}\nabbrev not : Bool → Bool\nnot true = false\nnot false = true\n\nabbrev also : Bool → Bool\nalso true = true\nalso false = false\n"
    );
    let chain = format!(
        "{base}\nabbrev twice : Bool → Bool\ntwice b = not (not b)\n\nabbrev thrice : Bool → Bool\nthrice b = twice (also b)\n"
    );
    let with_user_error = format!("{chain}\nabbrev wrong : Bool\nwrong = zero\n");
    let block = format!(
        "{NAT}\nmutual\n  data E : Type 0 where\n    e0 : E\n    e1 : F → E\n  data F : Type 0 where\n    f0 : F\n    f1 : E → F\nabbrev mutual\n  not : E → Bool\n  not e0 = true\n  not (e1 y) = same y\n  same : F → Bool\n  same f0 = false\n  same (f1 x) = not x\n"
    );
    let run = |src: String| {
        antt_terms::with_large_stack(move |_| {
            crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(Some((
                "not".to_string(),
                crate::session::hooks::UnwindKind::Panic,
            )));
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(None);
            let seen: Vec<_> = (c.decls.iter())
                .filter(|d| d.status != Status::Admitted)
                .map(|d| {
                    let kinds: Vec<String> = d.errors.iter().map(|e| e.kind.name()).collect();
                    (d.name.clone(), d.status, kinds)
                })
                .collect();
            (c.verdict(), seen)
        })
    };
    let (v, seen) = run(base);
    let kind = |k: &str| vec![k.to_string()];
    assert_eq!(
        seen,
        vec![("not".to_string(), Status::Rejected, kind("Internal"))]
    );
    assert_eq!(v, Verdict::RejectedElaboratorBug);
    assert_eq!(v.name(), "rejected:elaborator-bug");
    assert!(v.is_rejected() && !v.builds());
    let (v, seen) = run(chain);
    assert_eq!(
        seen[1..],
        [
            (
                "twice".to_string(),
                Status::Skipped,
                kind("DependsOnUnadmitted")
            ),
            (
                "thrice".to_string(),
                Status::Skipped,
                kind("DependsOnUnadmitted")
            )
        ]
    );
    assert_eq!(v, Verdict::RejectedElaboratorBug);
    let (v, _) = run(with_user_error);
    assert_eq!(v, Verdict::RejectedUser);
    let (v, seen) = run(block);
    assert!(
        seen.contains(&("same".to_string(), Status::Rejected, Vec::new())),
        "the block's other member is refused with it, with no error of its own: {seen:?}"
    );
    assert_eq!(v, Verdict::RejectedElaboratorBug, "{seen:?}");
}

/// The rule over reports built by hand, one row per case: which error kinds are antt's, what
/// counts for neither class, and what makes the verdict the user's.
#[test]
fn the_rejected_class_of_a_list_of_declaration_reports() {
    use crate::elab::error::{ElabError, ElabErrorKind as EK};
    use crate::session::{DeclReport, Status, Verdict};
    let span = crate::span::Span { start: 0, end: 0 };
    let decl = |status: Status, kinds: &[EK]| {
        let mut d = DeclReport::new(
            "d".to_string(),
            crate::report::DeclKind::Definition,
            span,
            status,
        );
        d.errors = (kinds.iter())
            .map(|k| ElabError::new(k.clone(), span, "x"))
            .collect();
        d
    };
    let bug = decl(Status::Rejected, &[EK::Internal]);
    let skipped = decl(Status::Skipped, &[EK::DependsOnUnadmitted]);
    let sibling = decl(Status::Rejected, &[]);
    let admitted = decl(Status::Admitted, &[]);
    let mut assumed = decl(Status::HasHoles, &[]);
    assumed.assumed = true;
    // a declaration with a goal, as elaboration leaves one
    let holed = antt_terms::with_large_stack(move |_| {
        let c = check_file(
            &format!("{NAT}\nabbrev h : Bool\nh = {{! !}}\n"),
            antt_terms::StackBudget::UNLIMITED,
        );
        c.decls.iter().find(|d| d.name == "h").expect("h").clone()
    });
    assert!(!holed.goals.is_empty());
    let mut bug_with_goal = holed.clone();
    bug_with_goal.status = Status::Rejected;
    bug_with_goal.errors = bug.errors.clone();
    let mut skipped_with_goal = holed.clone();
    skipped_with_goal.status = Status::Skipped;
    skipped_with_goal.errors = skipped.errors.clone();
    let bugs = Verdict::RejectedElaboratorBug;
    let users = Verdict::RejectedUser;
    let rows: Vec<(&str, Vec<DeclReport>, Verdict)> = vec![
        ("Internal", vec![admitted.clone(), bug.clone()], bugs),
        (
            "ClauseNotConfirmed",
            vec![decl(Status::Rejected, &[EK::ClauseNotConfirmed])],
            users,
        ),
        (
            "the kernel's Internal",
            vec![decl(
                Status::Rejected,
                &[EK::KernelRejected(antt_terms::ErrorKind::Internal)],
            )],
            bugs,
        ),
        (
            "another kernel refusal",
            vec![decl(
                Status::Rejected,
                &[EK::KernelRejected(antt_terms::ErrorKind::TypeMismatch)],
            )],
            users,
        ),
        (
            "with its dependents and a block's sibling",
            vec![bug.clone(), skipped.clone(), sibling.clone()],
            bugs,
        ),
        (
            "beside a hole admitted by its signature",
            vec![bug.clone(), assumed.clone()],
            bugs,
        ),
        (
            "beside a hole not admitted",
            vec![bug.clone(), holed.clone()],
            users,
        ),
        ("on a declaration with a goal", vec![bug_with_goal], users),
        // (the hole was met before the name at which the declaration's elaboration ended)
        (
            "beside a skipped declaration with a goal",
            vec![bug.clone(), skipped_with_goal],
            bugs,
        ),
        (
            "with a second error of another kind",
            vec![decl(Status::Rejected, &[EK::Internal, EK::MissingCases])],
            users,
        ),
        (
            "beside a user's error",
            vec![bug.clone(), decl(Status::Rejected, &[EK::MissingCases])],
            users,
        ),
        ("only skipped", vec![skipped.clone()], users),
        ("only a sibling", vec![sibling.clone()], users),
    ];
    for (what, decls, expected) in rows {
        assert_eq!(Verdict::of(&decls, None), expected, "{what}");
    }
    let stop = ElabError::new(EK::Parse, span, "x");
    assert_eq!(
        Verdict::of(&[bug], Some(&stop)),
        users,
        "a file that stopped"
    );
    assert_eq!(bugs.and(users), users);
    assert_eq!(Verdict::AcceptedWithHoles.and(bugs), bugs);
}

/// The four verdicts at a limit (spec §5.7): nothing is rejected for a reason of its own, and a limit was met: the
/// term arena's or the machine's memory, the stack, what a task may hold (bytes, rows, ids), the steps that it may
/// take (toil with them). (An error of a limit's kind says which limit it was: `message::an_error_of_a_limits_kind_names_its_limit`.)
#[test]
fn a_refusal_at_a_limit_is_no_rejection() {
    use crate::elab::error::{ElabError, ElabErrorKind as EK, Limit};
    use crate::report::DeclKind;
    use crate::session::{DeclReport, Status, Verdict};
    let at = crate::span::Span { start: 0, end: 1 };
    let limit = EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit);
    let refused = |errors: Vec<ElabError>| {
        let mut d = DeclReport::new("d".into(), DeclKind::Definition, at, Status::Rejected);
        d.errors = errors;
        d
    };
    let by = |r| ElabError::new(limit.clone(), at, "x").limited_by(r);
    let (room, memory, users, bugs) = (
        Verdict::OutOfStack,
        Verdict::OutOfMemory,
        Verdict::RejectedUser,
        Verdict::RejectedElaboratorBug,
    );
    for (r, named) in [
        (Limit::Stack, room),
        (Limit::Arena, memory),
        (Limit::Memory, memory),
        (Limit::Bytes, Verdict::MemoryLimit),
        (Limit::Rows, Verdict::MemoryLimit),
        (Limit::Ids, Verdict::MemoryLimit),
        (Limit::Steps, Verdict::StepLimit),
        (Limit::Toil, Verdict::StepLimit),
    ] {
        assert_eq!(
            Verdict::of(&[refused(vec![by(Some(r))])], None),
            named,
            "{r:?}"
        );
        assert!(!named.builds() && !named.is_rejected(), "{r:?}");
    }
    // where several were met: the run's memory, its stack, what a task may hold, its steps, the first of these
    let order = [memory, room, Verdict::MemoryLimit, Verdict::StepLimit];
    for (i, &worse) in order.iter().enumerate() {
        for &other in &order[i..] {
            assert_eq!(worse.and(other), worse);
            assert_eq!(other.and(worse), worse);
        }
    }
    let stack = || by(Some(Limit::Stack));
    let no_room = refused(vec![stack()]);
    assert!(no_room.not_checked() && !room.builds() && !room.is_rejected());
    assert!(!memory.builds() && !memory.is_rejected());
    // both wanting, on one declaration, in one file or in two modules: memory is named
    let arena = || by(Some(Limit::Arena));
    assert_eq!(
        Verdict::of(&[refused(vec![stack(), arena()])], None),
        memory
    );
    assert_eq!(
        Verdict::of(&[no_room.clone(), refused(vec![arena()])], None),
        memory
    );
    assert_eq!(
        Verdict::of(std::slice::from_ref(&no_room), Some(&arena())),
        memory
    );
    assert_eq!(room.and(memory), memory);
    // beside another error, on the declaration or in the file, the other error decides
    let wrong = || ElabError::new(EK::TypeMismatch, at, "x");
    let both = refused(vec![stack(), wrong()]);
    assert_eq!(Verdict::of(&[both], None), users);
    assert_eq!(
        Verdict::of(&[no_room.clone(), refused(vec![wrong()])], None),
        users
    );
    let bug = refused(vec![ElabError::new(EK::Internal, at, "x")]);
    assert_eq!(Verdict::of(&[no_room.clone(), bug], None), bugs);
    // (the same where the two stand on one declaration)
    let bug_at_a_limit = refused(vec![ElabError::new(EK::Internal, at, "x"), stack()]);
    assert_eq!(Verdict::of(&[bug_at_a_limit], None), bugs);
    // what was skipped for it does not count, and a stop for want of room is none of the user's
    let mut skipped = DeclReport::new("s".into(), DeclKind::Definition, at, Status::Skipped);
    skipped.errors = vec![ElabError::new(EK::DependsOnUnadmitted, at, "x")];
    assert_eq!(Verdict::of(&[no_room, skipped], None), room);
    assert_eq!(Verdict::of(&[], Some(&stack())), room);
    assert_eq!(Verdict::of(&[], Some(&wrong())), users);
    assert_eq!(room.and(Verdict::AcceptedWithHoles), room);
    assert_eq!(room.and(bugs), bugs);
    assert_eq!(memory.and(bugs), bugs);
    assert_eq!(
        (room.name(), memory.name()),
        ("out-of-stack", "out-of-memory")
    );
    // With a goal on the declaration, a refusal at a limit is the user's, and so is an `Internal` error. A goal of a hole that had been met when a
    // limit stopped the run does not count: the declaration reads as it does with no goal.
    let goals = antt_terms::with_large_stack(move |_| {
        let c = check_file(
            &format!("{NAT}\nabbrev h : Bool\nh = ?\n"),
            antt_terms::StackBudget::UNLIMITED,
        );
        let h = c.decls.iter().find(|d| d.name == "h").expect("h");
        h.goals.clone()
    });
    assert!(!goals.is_empty());
    let bug = || ElabError::new(EK::Internal, at, "x");
    for (what, errors, with_no_goal) in [
        ("a limit", vec![stack()], room),
        ("a bug", vec![bug()], bugs),
        ("a bug and a limit", vec![bug(), stack()], bugs),
        ("a user's error and a limit", vec![wrong(), stack()], users),
    ] {
        let mut d = refused(errors);
        assert_eq!(
            Verdict::of(std::slice::from_ref(&d), None),
            with_no_goal,
            "{what}"
        );
        d.goals = goals.clone();
        assert_eq!(
            Verdict::of(std::slice::from_ref(&d), None),
            users,
            "{what}, with a goal"
        );
        for g in &mut d.goals {
            g.met_before_a_stop = true;
        }
        assert_eq!(
            Verdict::of(std::slice::from_ref(&d), None),
            with_no_goal,
            "{what}, with a goal that was met before a stop"
        );
        // (one goal that counts is enough)
        d.goals.extend(goals.clone());
        assert_eq!(
            Verdict::of(&[d], None),
            users,
            "{what}, with a goal of each sort"
        );
    }
}

/// A resource-limit unwind inside the same boundary is NOT caught there: it is the task's own, and
/// reaches the task's boundary as the declaration's resource-limit rejection, as from anywhere else.
#[test]
fn a_resource_limit_inside_the_clause_check_is_the_tasks_refusal() {
    let src = format!("{NAT}\nabbrev not : Bool → Bool\nnot true = false\nnot false = true\n");
    let (kind, msg) = antt_terms::with_large_stack(move |_| {
        crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(Some((
            "not".to_string(),
            crate::session::hooks::UnwindKind::Limit,
        )));
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        crate::session::hooks::UNWIND_IN_THE_CLAUSE_CHECK.set(None);
        let d = c.decls.iter().find(|d| d.name == "not").expect("not");
        let e = d.errors.first().expect("rejected").clone();
        (e.kind.name(), e.message.finding())
    });
    assert_eq!(kind, "ResourceLimit", "{msg}");
}

/// The plain sentence says the required value as a text that means the same written in the clause: where it names a global that a variable of the clause hides, by the global's whole path.
#[test]
fn the_plain_sentence_writes_a_global_that_the_clause_hides_by_its_whole_path() {
    let src = format!(
        "{NAT}
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev two : ℕ
two = suc (suc zero)

abbrev hides : D false → ℕ
hides (df n) = two
hides (dl two i) = zero

abbrev names : D false → ℕ
names (df n) = two
names (dl n i) = zero
"
    );
    let (hides, names) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let first = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let e = d.errors.first().expect("rejected").clone();
            (e.kind.name(), e.message.finding())
        };
        (first("hides"), first("names"))
    });
    assert_eq!(names.0, "BoundaryMismatch", "{}", names.1);
    assert!(
        names.1.contains("and there it must be `two` (both taken"),
        "{}",
        names.1
    );
    assert_eq!(hides.0, "BoundaryMismatch", "{}", hides.1);
    assert!(
        hides
            .1
            .contains("and there it must be `scratch.T.two` (both taken"),
        "{}",
        hides.1
    );
}

/// … and so where it names a global that a `where`-bound function of the clause hides: that function is no binder of the context, and nothing prints primed apart from it.
#[test]
fn the_plain_sentence_writes_a_global_that_a_where_function_hides_by_its_whole_path() {
    let src = format!(
        "{NAT}
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev two : ℕ
two = suc (suc zero)

abbrev hides : D false → ℕ
hides (df n) = two
hides (dl n i) = two where
  two : ℕ
  two = zero

abbrev names : D false → ℕ
names (df n) = two
names (dl n i) = zero

-- inside the helper's OWN clauses its name already means it, before its body is done: `a` reads
-- the global (the helper is not bound yet where `a` stands), and the helper's path case must be it
abbrev inside : D false → ℕ
inside d = two d where
  a : ℕ
  a = two
  two : D false → ℕ
  two (df n) = a
  two (dl n i) = zero
"
    );
    let (hides, names, inside) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let first = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let e = d.errors.first().expect("rejected").clone();
            (e.kind.name(), e.message.finding())
        };
        (first("hides"), first("names"), first("inside"))
    });
    assert_eq!(names.0, "BoundaryMismatch", "{}", names.1);
    assert!(
        names.1.contains("and there it must be `two` (both taken"),
        "{}",
        names.1
    );
    // (what is written IS `two`, the helper: the global is told by its whole path)
    assert_eq!(hides.0, "BoundaryMismatch", "{}", hides.1);
    assert!(
        hides
            .1
            .contains("computes to `0`, and there it must be `scratch.T.two` (both taken"),
        "{}",
        hides.1
    );
    assert_eq!(inside.0, "BoundaryMismatch", "{}", inside.1);
    assert!(
        inside
            .1
            .contains("and there it must be `scratch.T.two` (both taken"),
        "{}",
        inside.1
    );
}

/// … and where the value is an abstraction over a dimension, which `Elab::printed_unlike_source` does not vouch for, the sentence
/// says what the case must be there, and that the notation is antt's.
#[test]
fn the_plain_sentence_remarks_on_a_printed_abstraction_over_a_dimension() {
    let src = format!(
        "{NAT}
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev lp : ℕ → (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
lp n = λ i. loop i

abbrev applied : D false → (y : 𝕀) → S¹ [ y = 0 ↦ base | y = 1 ↦ base ]
applied (df n) = λ y. lp n y
applied (dl n i) = λ y. base

abbrev plain : D false → ℕ
plain (df n) = suc n
plain (dl n i) = zero
"
    );
    let (applied, plain) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let first = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let e = d.errors.first().expect("rejected").clone();
            (e.kind.name(), e.message.finding())
        };
        (first("applied"), first("plain"))
    });
    assert_eq!(plain.0, "BoundaryMismatch", "{}", plain.1);
    assert!(
        plain.1.ends_with(
            "there it must be `suc n` (both taken with this match's index equations proved by `refl`)"
        ),
        "{}",
        plain.1
    );
    // (it must be `λ y. lp n y` there: said with the remark)
    assert_eq!(applied.0, "BoundaryMismatch", "{}", applied.1);
    assert!(
        applied.1.contains(
            "In plain terms: on that face what is written computes to `λ y. base`, and there it must be `λ y. lp n y` (both taken"
        ),
        "{}",
        applied.1
    );
    assert!(
        applied.1.ends_with(
            "the value is in the notation antt prints, which is not always source syntax)"
        ),
        "{}",
        applied.1
    );
}

/// The same remark goes with a value that prints an implicit argument bare in its position, or a projection
/// as `r.x`: the surface refuses both texts. Only a value whose every form is known to print as it is written is said without the remark.
#[test]
fn the_plain_sentence_remarks_on_what_the_surface_refuses_as_printed() {
    let src = format!(
        "{NAT}
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
record Pt : Type 0 where
  x : ℕ
  y : ℕ
abbrev idf : {{A : Type 0}} → A → A
idf a = a

abbrev implicit : D false → ℕ
implicit (df n) = idf (suc n)
implicit (dl n i) = n

abbrev as-printed : D false → ℕ
as-printed (df n) = idf (suc n)
as-printed (dl n i) = idf ℕ (suc n)

abbrev projection : Pt → D false → ℕ
projection r (df n) = r.x
projection r (dl n i) = n

abbrev of-a-call : (ℕ → Pt) → D false → ℕ
of-a-call g (df n) = (g n).x
of-a-call g (dl n i) = n

abbrev variable : (ℕ → ℕ) → D false → ℕ
variable f (df n) = f n
variable f (dl n i) = n

abbrev tuple : D false → ℕ × ℕ
tuple (df n) = (n , n)
tuple (dl n i) = (n , zero)

mod _ (k : ℕ) where
  abbrev plus-k : ℕ → ℕ
  plus-k n = suc n
  abbrev sibling : D false → ℕ
  sibling (df n) = plus-k n
  sibling (dl n i) = n
"
    );
    let [
        implicit,
        as_printed,
        projection,
        of_a_call,
        variable,
        tuple,
        sibling,
    ] = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        [
            "implicit",
            "as-printed",
            "projection",
            "of-a-call",
            "variable",
            "tuple",
            "sibling",
        ]
        .map(|n| {
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            d.errors.first().expect("rejected").message.finding()
        })
    });
    assert!(
        implicit.contains("there it must be `idf (suc n)` (both taken")
            && implicit.ends_with(
                "the value is in the notation antt prints, which is not always source syntax)"
            ),
        "{implicit}"
    );
    // (the value as printed is refused as source)
    assert!(!as_printed.contains("In plain terms"), "{as_printed}");
    // (a projection is printed as it is written, but its field might be one that cannot be named: so the remark)
    assert!(
        projection.contains("there it must be `r.x` (both taken")
            && projection.ends_with(
                "the value is in the notation antt prints, which is not always source syntax)"
            ),
        "{projection}"
    );
    assert!(
        of_a_call.contains("there it must be `(g n).x` (both taken")
            && of_a_call.ends_with("which is not always source syntax)"),
        "{of_a_call}"
    );
    // (a bound variable takes no implicit argument: applied, it prints as it is written)
    assert!(
        variable.ends_with(
            "there it must be `f n` (both taken with this match's index equations proved by `refl`)"
        ),
        "{variable}"
    );
    // (a form that is not vouched for, and of which nothing is known to say)
    assert!(
        tuple.ends_with(
            "proved by `refl`; the value is in the notation antt prints, which is not always source syntax)"
        ),
        "{tuple}"
    );
    // (an item of the `mod _` block is printed as it is written inside it, without the block's parameters)
    assert!(
        sibling.ends_with(
            "there it must be `plus-k n` (both taken with this match's index equations proved by `refl`)"
        ),
        "{sibling}"
    );
}

#[test]
fn review_cases_nested_across_types_ackermann_calls_under_split_holes() {
    let src = format!(
        "{NAT}{LIST}
-- a nested constructor of another data type than the column's
abbrev isZeroHead : List ℕ → Bool
isZeroHead [] = false
isZeroHead (zero ∷ xs) = true
isZeroHead (suc n ∷ xs) = false

abbrev h1 : Bool
h1 = isZeroHead (zero ∷ [])

-- lexicographic recursion: the inner call keeps the first argument at its refined form
abbrev ack : ℕ → ℕ → ℕ
ack zero n = suc n
ack (suc m) zero = ack m (suc zero)
ack (suc m) (suc n) = ack m (ack (suc m) n)

abbrev a22 : ℕ
a22 = ack (suc (suc zero)) (suc (suc zero))

-- calls on a field whose node generalized an argument that a later pattern refines
infixl 6 ◌+'◌
abbrev ◌+'◌ : ℕ → ℕ → ℕ
zero +' n = n
suc m +' zero = suc (m +' suc zero)
suc m +' suc n = suc (m +' n)

abbrev p1 : ℕ
p1 = suc (suc zero) +' zero

abbrev p2 : ℕ
p2 = suc (suc zero) +' suc (suc (suc zero))

-- a call on a field under a constructor whose other field is split below
data T : Type 0 where
  tleaf : T
  tc : ℕ → T → T

abbrev g : T → ℕ
g tleaf = zero
g (tc zero t) = zero
g (tc (suc k) tleaf) = suc (g (tc k tleaf))
g (tc (suc k) (tc m t')) = zero

abbrev gv : ℕ
gv = g (tc (suc (suc zero)) tleaf)
"
    );
    assert_eq!(nf(&src, "h1"), "true");
    // ack 2 2 = 7
    assert_eq!(
        nf(&src, "a22"),
        "suc (suc (suc (suc (suc (suc (suc zero))))))"
    );
    // as equations: 2 +' 0 = suc (1 +' 1) = suc (suc (0 +' 0)) = 2; 2 +' 3 = suc (1 +' 2) =
    // suc (suc (0 +' 1)) = 3 — the call's second argument is something other than that argument's
    // current form
    assert_eq!(nf(&src, "p1"), "suc (suc zero)");
    assert_eq!(nf(&src, "p2"), "suc (suc (suc zero))");
    // g (tc 2 tleaf) = suc (g (tc 1 tleaf)) = suc (suc (g (tc 0 tleaf))) = 2
    assert_eq!(nf(&src, "gv"), "suc (suc zero)");
}

#[test]
fn holes_in_clause_bodies_report_goals_once_and_are_not_elaborator_bugs() {
    let src = format!("{NAT}\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = {{! n !}}\n");
    let (status, goals, errors) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "pred")
            .expect("pred")
            .clone();
        (format!("{:?}", d.status), d.goals.len(), d.errors.len())
    });
    assert_eq!((status.as_str(), goals, errors), ("HasHoles", 1, 0));
}

#[test]
fn sibling_splits_of_one_argument_in_different_branches_see_their_own_types() {
    // the type oracle caches the eliminator head per (depth, variable); two splits of the same
    // argument at the same depth under DIFFERENT constructors of an earlier split must not share
    // it — here P true forces to ℕ and P false to List ℕ
    let src = format!(
        "{NAT}{LIST}
abbrev P : Bool → Type 0
P true = ℕ
P false = List ℕ

abbrev f : (b : Bool) → ℕ → P b → ℕ
f true zero p = zero
f true (suc n) p = zero
f false zero [] = zero
f false zero (x ∷ xs) = suc zero
f false (suc n) p = zero

abbrev r : ℕ
r = f false zero (zero ∷ [])
"
    );
    assert_eq!(nf(&src, "r"), "suc zero");
}

#[test]
fn an_overloaded_constructor_in_a_structural_call_is_read_per_candidate() {
    // ℕ.suc and T.suc have the same explicit arity and different implicit layouts; the call
    // `deep (suc n)` must still be read as ℕ's suc (the one the split took)
    let src = format!(
        "{NAT}
data T : Type 0 where
  base : T
  suc : {{k : ℕ}} → T → T

abbrev deep : ℕ → ℕ
deep zero = zero
deep (suc zero) = suc zero
deep (suc (suc n)) = suc (deep (suc n))

abbrev d : ℕ
d = deep (suc (suc (suc zero)))
"
    );
    assert_eq!(nf(&src, "d"), "ℕ.suc (ℕ.suc (ℕ.suc zero))");
}

#[test]
fn elim_as_an_expression() {
    let src = format!(
        "{NAT}
-- as a λ: the eliminator on the argument it stands for
abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

-- on a scrutinee, with a recursive call through the node (double stands for its own argument)
abbrev double : ℕ → ℕ
double = elim [ zero ↦ zero | suc (n → h) ↦ suc (suc h) ]

-- a named hypothesis in a case
abbrev double' : ℕ → ℕ
double' n = elim n [ zero ↦ zero | suc (m → h) ↦ suc (suc h) ]

abbrev not : Bool → Bool
not b = elim b [ true ↦ false | false ↦ true ]

-- inside a clause body, on a pattern variable: the call resolves through the CLAUSE's split on m
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = elim n [ zero ↦ suc m | suc k ↦ suc (suc (m + k)) ]

-- a non-variable scrutinee: constant motive
abbrev isZ : ℕ → Bool
isZ n = elim (pred n) [ zero ↦ true | suc _ ↦ false ]

abbrev p3 : ℕ
p3 = pred (suc (suc (suc zero)))

abbrev d2 : ℕ
d2 = double (suc (suc zero))

abbrev d2' : ℕ
d2' = double' (suc (suc zero))

abbrev nn : Bool
nn = not (not false)

abbrev s : ℕ
s = suc (suc zero) + suc zero

abbrev z1 : Bool
z1 = isZ (suc zero)
"
    );
    assert_eq!(nf(&src, "p3"), "suc (suc zero)");
    assert_eq!(nf(&src, "d2"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "d2'"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "nn"), "false");
    // (suc m) + (suc k) = suc (suc (m + k)): 2 + 1 = suc (suc (1 + 0)) = suc (suc 1) = 3
    assert_eq!(nf(&src, "s"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "z1"), "true");
}

#[test]
fn elim_errors() {
    let src = format!("{NAT}\nabbrev pred : ℕ → ℕ\npred = elim [ suc n ↦ n ]\n");
    let (kind, msg) = first_error(&src, "pred");
    assert_eq!(kind, "MissingCases", "{msg}");
    assert_eq!(super::told_to_write(&msg), ["zero ↦ "], "{msg}");
    // under two nested splits `half k` is two constructors deep from the argument: nobody's
    // hypothesis
    let src = format!(
        "{NAT}\nabbrev half : ℕ → ℕ\nhalf = elim [ zero ↦ zero | suc n ↦ elim n [ zero ↦ zero | suc k ↦ suc (half k) ] ]\n"
    );
    let (kind, msg) = first_error(&src, "half");
    assert_eq!(kind, "NotStructural", "{msg}");
    // nor is a call read THROUGH an inner `elim` (its split re-binds nothing, so that reading
    // would hold only extensionally): name the inner hypothesis instead — it is the enclosing
    // case at n := k, i.e. step2 (suc k)
    let src = format!(
        "{NAT}\nabbrev step2 : ℕ → ℕ\nstep2 = elim [ zero ↦ zero | suc n ↦ elim n [ zero ↦ zero | suc k ↦ suc (step2 (suc k)) ] ]\n"
    );
    let (kind, msg) = first_error(&src, "step2");
    assert_eq!(kind, "NotStructural", "{msg}");
    // naming the inner elim's hypothesis: h is THAT eliminator at k — here the enclosing case
    // `elim n […]` at n := k, i.e. step2 (suc k) (no case uses anything else that depends on n)
    let src = format!(
        "{NAT}\nabbrev step2 : ℕ → ℕ\nstep2 = elim [ zero ↦ zero | suc n ↦ elim n [ zero ↦ zero | suc (k → h) ↦ suc h ] ]\nabbrev v : ℕ\nv = step2 (suc (suc (suc (suc zero))))\n"
    );
    // step2 (suc (suc k)) = suc (step2 (suc k)), step2 1 = step2 0 = 0: step2 4 = 3
    assert_eq!(nf(&src, "v"), "suc (suc (suc zero))");
    // the same by clauses
    let src = format!(
        "{NAT}\nabbrev step2 : ℕ → ℕ\nstep2 zero = zero\nstep2 (suc zero) = zero\nstep2 (suc (suc k)) = suc (step2 (suc k))\nabbrev v : ℕ\nv = step2 (suc (suc (suc (suc zero))))\n"
    );
    assert_eq!(nf(&src, "v"), "suc (suc (suc zero))");
}

#[test]
fn elim_with_no_cases_nested_cases_and_in_synthesis_position() {
    let src = format!(
        "{NAT}
data ⊥ : Type 0 where

abbrev absurd : (A : Type 0) → ⊥ → A
absurd A e = elim e [ ]

-- nested constructor patterns in cases split the field further

abbrev pred2 : ℕ → ℕ
pred2 = elim [ zero ↦ zero | suc zero ↦ zero | suc (suc n) ↦ n ]

abbrev q : ℕ
q = pred2 (suc (suc (suc zero)))

"
    );
    nf(&src, "absurd");
    assert_eq!(nf(&src, "q"), "suc zero");
    // naming the hypothesis of a field two patterns deep inside ONE elim is refused (it would be
    // the inner eliminator's, capturing the outer one's at a stale instance)
    let src = format!(
        "{NAT}\nabbrev bad : ℕ → ℕ\nbad = elim [ zero ↦ zero | suc zero ↦ zero | suc (suc (n → h)) ↦ suc h ]\n"
    );
    let (kind, msg) = first_error(&src, "bad");
    assert_eq!(kind, "Scope", "{msg}");
    let src = format!("{NAT}\nabbrev bad : ℕ\nbad = (elim [ zero ↦ zero | suc n ↦ n ]) zero\n");
    let (kind, _) = first_error(&src, "bad");
    assert_eq!(kind, "CannotInfer");
}

#[test]
fn an_elim_lambda_after_an_implicit_binder_recurses_on_the_right_argument() {
    // {A} stands before the ℕ that the elim matches: the hypothesis is that of argument 2, not of A (so pin the value). With {A} written as a
    // pattern the hypothesis is had. Where the elim itself opens {A}, the field's type does not decide it, and no hypothesis can be named.
    let src = format!(
        "{NAT}
abbrev count : {{A : Type 0}} → ℕ → A → ℕ
count = elim [ zero ↦ λ a. zero | suc (n → h) ↦ λ a. suc (h a) ]

-- with the implicit written as a pattern
abbrev count' : {{A : Type 0}} → ℕ → A → ℕ
count' {{A}} = elim [ zero ↦ λ a. zero | suc (n → h) ↦ λ a. suc (suc (h a)) ]

abbrev c2 : ℕ
c2 = count' {{A = Bool}} (suc (suc zero)) true
"
    );
    assert_eq!(first_error(&src, "count").0, "CannotInfer");
    assert_eq!(nf(&src, "c2"), "suc (suc (suc (suc zero)))");
}

#[test]
fn a_call_of_the_function_in_a_case_of_an_elim_is_no_recursion() {
    // an elim-λ that is NOT the body (an argument of something else): no node
    let src = format!(
        "{NAT}\nabbrev shift : (ℕ → ℕ) → ℕ → ℕ\nshift h n = h (suc n)\nabbrev f : ℕ → ℕ\nf = shift (elim [ zero ↦ zero | suc n ↦ suc (f n) ])\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // an elim on a named variable is not a node either: f n = elim n [ zero ↦ n | suc k ↦ f k ] must not
    // silently become f n = n
    let src = format!("{NAT}\nabbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ n | suc k ↦ f k ]\n");
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    let src = format!("{NAT}\nabbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc k ↦ f k ]\n");
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // under a constructor in a single clause
    let src =
        format!("{NAT}\nabbrev f : ℕ → ℕ\nf x = suc (elim x [ zero ↦ zero | suc m ↦ f m ])\n");
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // a chain of elim-λs for successive arguments recurses by a named hypothesis, later arguments passed to
    // it
    let src = format!(
        "{NAT}
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
◌+◌ = elim
  [ zero ↦ elim [ zero ↦ zero | suc k ↦ suc k ]
  | suc (m → h) ↦ elim [ zero ↦ suc m | suc k ↦ suc (suc (h k)) ]
  ]

abbrev five : ℕ
five = suc (suc zero) + suc (suc (suc zero))

-- the later argument is a PARAMETER of the earlier hypothesis: any value may be passed there,
-- not just the case's own pattern (g 2 0 = suc (g 1 1) = suc (suc (suc (g 0 0))) = 3)
abbrev g : ℕ → ℕ → ℕ
g = elim
  [ zero ↦ elim [ zero ↦ zero | suc _ ↦ zero ]
  | suc (m → h) ↦ elim [ zero ↦ suc (h (suc zero)) | suc k ↦ suc (suc (h zero)) ]
  ]

abbrev g20 : ℕ
g20 = g (suc (suc zero)) zero
"
    );
    assert_eq!(nf(&src, "five"), "suc (suc (suc (suc (suc zero))))");
    assert_eq!(nf(&src, "g20"), "suc (suc (suc zero))");
}

#[test]
fn elim_review_round_two_cases() {
    // an elim-λ inside a compound SCRUTINEE is not the next argument (token must not leak)
    let src = format!(
        "{NAT}\nabbrev app : (ℕ → ℕ) → ℕ → ℕ\napp g x = g x\nabbrev f : ℕ → ℕ → ℕ\nf a = elim (app (elim [ zero ↦ zero | suc n ↦ suc (suc (f a n)) ]) a) [ zero ↦ λ y. zero | suc k ↦ λ y. suc k ]\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // an elim on the variable being recursed on: its cases still reach the CLAUSE's hypothesis,
    // written with the variable itself (it stays in scope and is not refined for that purpose)
    let src = format!(
        "{NAT}
abbrev f : ℕ → ℕ → ℕ
f zero y = y
f (suc m) y = elim m [ zero ↦ f m y | suc k ↦ f m (suc y) ]

abbrev r : ℕ
r = f (suc (suc (suc zero))) zero
"
    );
    // f 3 0 = f 2 1 (m=2=suc 1) = f 1 2 (m=1=suc 0) = f 0 2 (m = 0: zero case) = 2
    assert_eq!(nf(&src, "r"), "suc (suc zero)");
    // a clause ending in a tail elim-λ whose cases call on the clause's field and on their own
    let src = format!(
        "{NAT}
abbrev h2 : ℕ → ℕ → ℕ
h2 zero = λ y. y
h2 (suc m) = elim [ zero ↦ h2 m zero | suc (k → h) ↦ suc h ]

abbrev w : ℕ
w = h2 (suc zero) (suc (suc zero))
"
    );
    // h2 1 2 = suc (h2 1 1) = suc (suc (h2 1 0)) = suc (suc (h2 0 0)) = 2
    assert_eq!(nf(&src, "w"), "suc (suc zero)");
}

#[test]
fn an_elim_lambda_inside_a_non_genuine_elim_is_not_the_next_argument() {
    let src = format!(
        "{NAT}\nabbrev app : (ℕ → ℕ → ℕ) → ℕ → ℕ\napp k y = k zero (suc y)\nabbrev f : ℕ → ℕ → ℕ\nf n = app (elim [ zero ↦ elim [ zero ↦ zero | suc m ↦ suc (f n m) ] | suc _ ↦ λ y. zero ])\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ → ℕ\nf n = elim n [ zero ↦ elim [ zero ↦ zero | suc m ↦ suc (f n m) ] | suc k ↦ λ y. y ]\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // a let VALUE at the body's own level is not tail position either (token-only guard)
    let src = format!(
        "{NAT}\nabbrev shift : (ℕ → ℕ) → ℕ → ℕ\nshift h n = h (suc n)\nabbrev f : ℕ → ℕ → ℕ\nf a = let g : ℕ → ℕ = elim [ zero ↦ zero | suc n ↦ f a n ] in shift g a\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "NotStructural", "{msg}");
    // (2) an implicit written under another name in the pattern is still aligned by its
    // signature name in a call
    let src = format!(
        "{NAT}
abbrev cnst : {{A : Type 0}} → ℕ → A → A
cnst {{A = X}} = elim [ zero ↦ λ a. a | suc (m → h) ↦ λ a. h a ]

abbrev c : ℕ
c = cnst {{A = ℕ}} (suc (suc zero)) (suc zero)
"
    );
    assert_eq!(nf(&src, "c"), "suc zero");
}

#[test]
fn an_elim_on_a_field_of_a_compound_scrutinee() {
    // the outer elim's scrutinee is not a variable (a pseudo-column the function does not take);
    // an inner elim on one of ITS fields must still find its column
    let src = format!(
        "{NAT}
abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

abbrev f : ℕ → ℕ
f n = elim (pred n) [ zero ↦ zero | suc k ↦ elim k [ zero ↦ zero | suc j ↦ j ] ]

abbrev g : ℕ → ℕ → ℕ
g n = λ m. elim m [ zero ↦ zero | suc k ↦ elim k [ zero ↦ n | suc j ↦ j ] ]

abbrev v : ℕ
v = f (suc (suc (suc (suc zero))))

abbrev w : ℕ
w = g zero (suc (suc (suc zero)))
"
    );
    // f 4: pred 4 = 3 = suc 2; k = 2 = suc 1 → j = 1
    assert_eq!(nf(&src, "v"), "suc zero");
    // g 0 3: m = 3 = suc 2, k = 2 = suc 1 → 1
    assert_eq!(nf(&src, "w"), "suc zero");
}

#[test]
fn the_cases_of_an_elim_on_a_named_variable_may_not_use_the_variable() {
    // n inside `suc (m → h) ↦ n * h` would be the OUTER n (the eliminator does not substitute it):
    // rejected with the fix in the message, rather than silently not factorial
    let src = format!(
        "{NAT}
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

abbrev fact : ℕ → ℕ
fact n = elim n [ zero ↦ suc zero | suc (m → h) ↦ n * h ]
"
    );
    let (kind, msg) = first_error(&src, "fact");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(msg.contains("is `suc m`"), "{msg}");
    // written with the constructor it is factorial
    let src2 = src.replace("↦ n * h ]", "↦ suc m * h ]")
        + "\nabbrev f3 : ℕ\nf3 = fact (suc (suc (suc zero)))\n";
    assert_eq!(nf(&src2, "f3"), "suc (suc (suc (suc (suc (suc zero)))))");
    // a recursive call through the enclosing clause's hypothesis may still name the variable
    // (it is that clause's m; the call became the hypothesis)
    let src3 = format!(
        "{NAT}\nabbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc m) y = elim m [ zero ↦ f m y | suc k ↦ f m (suc y) ]\nabbrev r : ℕ\nr = f (suc (suc (suc zero))) zero\n"
    );
    assert_eq!(nf(&src3, "r"), "suc (suc zero)");
}

#[test]
fn scrutinee_use_is_judged_on_the_written_name() {
    // an inner elim whose type PARAMETER is the scrutinee is not a written use
    let src = format!(
        "{NAT}
data W (n : ℕ) : Type 0 where
  mk : ℕ → W n

abbrev g : (n : ℕ) → W n → ℕ
g n w = elim n [ zero ↦ elim w [ mk k ↦ k ] | suc m ↦ zero ]

abbrev v : ℕ
v = g zero (mk (suc zero))
"
    );
    assert_eq!(nf(&src, "v"), "suc zero");
    // with a written motive the cases may use the variable
    let src = format!(
        "{NAT}
abbrev g : (P : ℕ → ℕ → Type 0) → ((a : ℕ) → (b : ℕ) → P a b) → (n : ℕ) → P n n
g P p n = elim n as (λ x. P x n) [ zero ↦ p zero n | suc m ↦ p (suc m) n ]
"
    );
    nf(&src, "g");
    // an inner elim ON the outer elim's variable is a use of it (a bare-variable scrutinee too)
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ elim n [ zero ↦ suc zero | suc _ ↦ zero ] ]\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    // a use of an OUTER elim's variable inside an inner elim's case is still a use
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ → ℕ\nf n k = elim n [ zero ↦ zero | suc m ↦ elim k [ zero ↦ n | suc j ↦ j ] ]\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(msg.contains("is `suc m`"), "{msg}");
    // the message names the nested case pattern it is under
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc zero ↦ zero | suc (suc k) ↦ n ]\n"
    );
    let (kind, msg) = first_error(&src, "f");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(msg.contains("is `suc (suc k)`"), "{msg}");
    // passing the variable where an enclosing hypothesis is APPLIED to it is a use (the method
    // would close over the unmatched value): suc a + n by an elim on n must write suc k
    let src = format!(
        "{NAT}\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc a + n = elim n [ zero ↦ suc a | suc k ↦ suc (suc (a + n)) ]\n"
    );
    let (kind, msg) = first_error(&src, "◌+◌");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
}

/// What the refusal of a use of the matched variable advises is followed, and admitted. It gives an edit for each of two cases.
/// `value`: the matched value is meant, and the case's pattern serves; `blank`: once its `_` has a name. `kept`: the type of a variable bound before the
/// `elim` has the unmatched value: there the pattern does not fit, and `_` or a written motive serves. `dependent`: the type of the `elim` mentions
/// the variable, so the motive binds it. `indexed`: the variable's type has an index, so the motive binds that too.
#[test]
fn what_the_refusal_of_the_matched_variable_advises_is_admitted() {
    const VEC: &str = "data Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n";
    let text = |name: &str, ty: &str, body: &str| {
        format!("{NAT}\n{VEC}\nabbrev {name} : (n : ℕ) → Vec ℕ n → {ty}\n{name} n u = {body}\n")
    };
    let refused = |name: &str, ty: &str, body: &str| first_error(&text(name, ty, body), name);
    let admitted = |name: &str, ty: &str, body: &str| {
        nf(&text(name, ty, body), name);
    };
    let (kind, msg) = refused("value", "ℕ", "elim n [ zero ↦ zero | suc k ↦ n ]");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(
        msg.contains(" — for the matched value, write `suc k` — "),
        "{msg}"
    );
    admitted("value", "ℕ", "elim n [ zero ↦ zero | suc k ↦ suc k ]");
    let (kind, msg) = refused("blank", "ℕ", "elim n [ zero ↦ zero | suc _ ↦ n ]");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(
        msg.contains("write `suc _`, with a name for each `_`, in the pattern too — "),
        "{msg}"
    );
    let (_, msg) = refused("rest", "ℕ", "elim n [ zero ↦ zero | _ ↦ n ]");
    assert!(
        msg.contains("put a new name in place of that `_`, and write that name here — "),
        "{msg}"
    );
    admitted("rest", "ℕ", "elim n [ zero ↦ zero | m ↦ m ]");
    let call = "g : ℕ → ℕ\ng zero = zero\ng (suc m) = elim m [ suc (k → h) ↦ h | _ ↦ g m ]\n";
    let (kind, msg) = first_error(&format!("{NAT}\n{call}"), "g");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(!msg.contains("to call at"), "{msg}");
    let kept = |ty: &str| format!("[ zero ↦ zero | suc k ↦ let c : {ty} = u in k ]");
    let (kind, msg) = refused("kept", "ℕ", &format!("elim n {}", kept("Vec ℕ n")));
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(
        msg.contains("write `_` where the rest decides it, or give the `elim` a motive, `elim n as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `n` in it and `ī` for the indices of the type of `n`, if it has any"),
        "{msg}"
    );
    // (the pattern is the wrong edit here, which is why the refusal tells the two cases apart)
    let (kind, msg) = refused("kept", "ℕ", &format!("elim n {}", kept("Vec ℕ (suc k)")));
    assert_eq!(kind, "TypeMismatch", "{msg}");
    admitted("kept", "ℕ", &format!("elim n {}", kept("Vec ℕ _")));
    admitted(
        "kept",
        "ℕ",
        &format!("elim n as (λ x. ℕ) {}", kept("Vec ℕ n")),
    );
    const CASES: &str = "[ zero ↦ vnil | suc k ↦ let c : Vec ℕ n = u in vcons k (fill k) ]";
    let fill =
        "abbrev fill : (n : ℕ) → Vec ℕ n\nfill zero = vnil\nfill (suc k) = vcons k (fill k)\n";
    let dependent = |motive: &str| {
        format!(
            "{NAT}\n{VEC}\n{fill}\nabbrev dependent : (n : ℕ) → Vec ℕ n → Vec ℕ n\ndependent n u = elim n {motive}{CASES}\n"
        )
    };
    // (with no motive the goal is left alone, and the first case does not fit it)
    let (kind, msg) = first_error(&dependent(""), "dependent");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    nf(&dependent("as (λ x. Vec ℕ x) "), "dependent");
    let indexed = |motive: &str| {
        format!("elim u {motive}[ vnil ↦ zero | vcons x xs ↦ let c : Vec ℕ n = u in x ]")
    };
    // (with no motive it is refused before the use of `u` is met: `n` is bound outside the `elim`)
    let (kind, msg) = refused("indexed", "ℕ", &indexed(""));
    assert_eq!(kind, "IndexEquationNotSolved", "{msg}");
    assert!(msg.contains("give the `elim` a motive"), "{msg}");
    admitted("indexed", "ℕ", &indexed("as (λ i x. ℕ) "));
}

/// An `elim` expression solves nothing that is bound outside it. So no goal in a case of one shows a variable that no binder of the case can name (an earlier claim was
/// about such goals): `before`, a bare `elim [ … ]` as a clause's whole right-hand side at an index that the clause has bound, and `nested`, a nested `refl` between two arguments, are refused.
/// With its motive written, or by clauses, each is admitted.
#[test]
fn an_elim_that_would_refine_what_is_bound_outside_it_is_refused_and_its_remedies_are_admitted() {
    const PRE: &str = "data Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\n\
                       data M (A : Type 0) : Type 0 where\n  no : M A\n  ju : A → M A\n\n\
                       data D (A : Type 0) : Type 0 where\n  yes : A → D A\n  nope : D A\n";
    let refused = |text: &str, name: &str| {
        let (kind, msg) = first_error(&format!("{NAT}\n{PRE}\n{text}"), name);
        assert_eq!(kind, "IndexEquationNotSolved", "{text}: {msg}");
    };
    let admitted = |text: &str, name: &str| {
        nf(&format!("{NAT}\n{PRE}\n{text}"), name);
    };
    const BEFORE: &str = "abbrev before : {n : ℕ} → Vec ℕ n → Vec ℕ n → Vec ℕ n\n";
    refused(
        &format!("{BEFORE}before {{n = k}} v = elim [ vnil ↦ vnil | vcons {{n = m}} x xs ↦ ? ]\n"),
        "before",
    );
    refused(
        &format!(
            "{BEFORE}before {{n = k}} v y = elim y [ vnil ↦ vnil | vcons {{n = m}} x xs ↦ let h : Vec ℕ k = v in vcons x xs ]\n"
        ),
        "before",
    );
    admitted(
        &format!(
            "{BEFORE}before {{n = k}} v y = elim y as (λ j _. Vec ℕ j) [ vnil ↦ vnil | vcons {{n = m}} x xs ↦ let h : Vec ℕ k = v in vcons x xs ]\n"
        ),
        "before",
    );
    admitted(
        &format!(
            "{BEFORE}before v vnil = vnil\nbefore v (vcons {{n = m}} x xs) = let h : Vec ℕ (suc m) = v in vcons x xs\n"
        ),
        "before",
    );
    const NESTED: &str = "abbrev nested : (a b : ℕ) → D (Prim.Id ℕ a b) → Vec ℕ a → M (Vec ℕ b)\n";
    refused(
        &format!("{NESTED}nested a b d v = elim d [ yes refl ↦ ? | nope ↦ no ]\n"),
        "nested",
    );
    refused(
        &format!(
            "{NESTED}nested a b d v = elim d [ yes e ↦ elim e [ refl ↦ let h : M (Vec ℕ a) = ju v in h ] | nope ↦ no ]\n"
        ),
        "nested",
    );
    admitted(
        &format!("{NESTED}nested a b (yes refl) v = ju v\nnested a b nope v = no\n"),
        "nested",
    );
}

#[test]
fn an_elim_on_a_named_variable_is_a_local_eliminator() {
    // Its methods close over the context AS IT STANDS, the enclosing clause's hypotheses
    // included, and `(k → hk)` names THIS eliminator's result at k — not "g at suc k". Here the suc-case's methods capture r = g m; hk re-enters them with that
    // same r at every depth, so g (suc m) ≡ suc (g m) for every m and g 2 = 2. (Reading hk as
    // "g (suc k)" would give g 2 = g 1 = 1 — that function is the clause form below.) Documented
    // in docs/elaborator/s4 §4.10's as-built note; the alternative that makes the elim a split
    // of g itself was measured and is recorded there.
    let src = format!(
        "{NAT}\nabbrev g : ℕ → ℕ\ng zero = zero\ng (suc m) = let r = g m in elim m [ zero ↦ suc r | suc (k → hk) ↦ hk ]\nabbrev t : ℕ\nt = g (suc (suc zero))\n"
    );
    assert_eq!(nf(&src, "t"), "suc (suc zero)");
    // with `g m` written inside the case the text reads as if m were zero there: refused
    let src = format!(
        "{NAT}\nabbrev g : ℕ → ℕ\ng zero = zero\ng (suc m) = elim m [ zero ↦ suc (g m) | suc (k → hk) ↦ hk ]\n"
    );
    let (kind, msg) = first_error(&src, "g");
    assert_eq!(kind, "ScrutineeInCase", "{msg}");
    assert!(msg.contains("names its induction hypothesis"), "{msg}");
    // the clause form of the other reading: g 2 = g 1 = suc (g 0) = 1
    let src = format!(
        "{NAT}\nabbrev g : ℕ → ℕ\ng zero = zero\ng (suc zero) = suc (g zero)\ng (suc (suc k)) = g (suc k)\nabbrev t : ℕ\nt = g (suc (suc zero))\n"
    );
    assert_eq!(nf(&src, "t"), "suc zero");
    // without a named inner hypothesis there is no re-entry: the enclosing hypothesis is used
    // once per call, so recursion on m through the clause's hypothesis is plain — three deep
    let src = format!(
        "{NAT}
abbrev f : ℕ → ℕ → ℕ
f zero y = y
f (suc m) y = elim m [ zero ↦ f m (suc y) | suc zero ↦ f m (suc (suc y)) | suc (suc k) ↦ f m y ]

abbrev a : ℕ
a = f (suc (suc (suc zero))) zero
"
    );
    // f 3 0: m = 2 = suc (suc 0) → f 2 0; m = 1 = suc zero → f 1 2; m = 0 → f 0 3 = 3
    assert_eq!(nf(&src, "a"), "suc (suc (suc zero))");
    // an independent fold over the matched variable names its hypothesis freely (f (suc m) y = m + y)
    let src = format!(
        "{NAT}\nabbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc m) y = elim m [ zero ↦ y | suc (k → hk) ↦ suc hk ]\nabbrev b : ℕ\nb = f (suc (suc (suc zero))) (suc zero)\n"
    );
    // f 3 1 = (m = 2) 2 + 1 = 3
    assert_eq!(nf(&src, "b"), "suc (suc (suc zero))");
}

#[test]
fn an_elim_with_a_written_motive_on_an_indexed_scrutinee_is_j() {
    // the identity family as an indexed data type and its eliminator through `elim p as P`:
    // the motive ranges over the index then the scrutinee; J computes on refl exactly
    let src = format!(
        "{NAT}
data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

abbrev J : (A : Type 0) → (a : A) → (P : (b : A) → Id A a b → Type 0) → P a refl → (b : A) → (p : Id A a b) → P b p
J A a P d b p = elim p as P [ refl ↦ d ]

abbrev subst : (A : Type 0) → (P : A → Type 0) → (a : A) → (b : A) → Id A a b → P a → P b
subst A P a b e = J A a (λ y q. P a → P y) (λ t. t) b e

abbrev tr : (A : Type 0) → (P : A → Type 0) → (a : A) → (b : A) → Id A a b → P b → P a
tr A P a b e = J A a (λ y q. P y → P a) (λ t. t) b e

abbrev cong : (A : Type 0) → (B : Type 0) → (f : A → B) → (a : A) → (b : A) → Id A a b → Id B (f a) (f b)
cong A B f a b e = J A a (λ y q. Id B (f a) (f y)) refl b e

abbrev two : ℕ
two = subst ℕ (λ k. ℕ) zero zero refl (suc (suc zero))

abbrev c : Id ℕ (suc zero) (suc zero)
c = cong ℕ ℕ suc zero zero refl
"
    );
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    assert_eq!(nf(&src, "c"), "refl");
    // without `as`: `b` is bound outside the `elim`, where nothing is solved
    let src2 = src.replace(
        "J A a P d b p = elim p as P [ refl ↦ d ]",
        "J A a P d b p = elim p [ refl ↦ d ]",
    );
    assert_eq!(first_error(&src2, "J").0, "IndexEquationNotSolved");
    // at a non-variable index (Id A a a — K) matches §7.8's equations apply and the reflexive one is
    // stuck: `a_local_elim_binds_nothing_of_the_context_again` below
    // a motive of the wrong shape is refused with the eliminator's expected motive type
    let src3 = src.replace(
        "J A a P d b p = elim p as P [ refl ↦ d ]",
        "J A a P d b p = elim p as (λ q. P b q) [ refl ↦ d ]",
    );
    let (kind, msg) = first_error(&src3, "J");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    // a motive that is not a λ must synthesize exactly the eliminator's motive parameter
    let src5 = src.replace(
        "J A a P d b p = elim p as P [ refl ↦ d ]",
        "J A a P d b p = elim p as (P b) [ refl ↦ d ]",
    );
    let (kind, msg) = first_error(&src5, "J");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    assert!(
        msg.contains("the scrutinee's indices, then the scrutinee"),
        "{msg}"
    );
    // one of the right type whose instance at the scrutinee is not the goal
    let src6 = src.replace(
        "J A a P d b p = elim p as P [ refl ↦ d ]",
        "J A a P d b p = elim p as (λ b' q. P a refl) [ refl ↦ d ]",
    );
    let (kind, msg) = first_error(&src6, "J");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    assert!(msg.contains("at the scrutinee"), "{msg}");
}

#[test]
fn the_prelude_is_in_scope_and_shadowable() {
    // Id / refl / J / tr / J' / Unit / tt come from the built-in prelude; J and J' compute on refl
    let src = format!(
        "{NAT}
abbrev two : ℕ
two = tr {{0, 0}} ℕ zero (λ k. ℕ) zero refl (suc (suc zero))

abbrev sym : (a : ℕ) → (b : ℕ) → Id {{0}} ℕ a b → Id {{0}} ℕ b a
sym a b e = J' {{0, 0}} ℕ b (λ x q. Id {{0}} ℕ b x) refl a e

abbrev s : Id {{0}} ℕ zero zero
s = sym zero zero refl

abbrev u : Unit {{0}}
u = tt

-- tr and J' compute on refl by CONVERSION (matches §7.1 relies on it): these hold by refl
abbrev trβ : Id {{0}} ℕ (tr {{0, 0}} ℕ zero (λ k. ℕ) zero refl (suc zero)) (suc zero)
trβ = refl

abbrev J'β : Id {{0}} ℕ (J' {{0, 0}} ℕ zero (λ x q. ℕ) (suc zero) zero refl) (suc zero)
J'β = refl

"
    );
    // the printed `Prim.…` names round-trip, and reach the prelude past a shadowing declaration
    let shadowed = format!(
        "{NAT}
abbrev refl : ℕ
refl = zero

abbrev p : Prim.Id {{0}} ℕ zero zero
p = Prim.refl

abbrev q : ℕ
q = Prim.tr {{0, 0}} ℕ zero (λ k. ℕ) zero Prim.refl refl
"
    );
    assert_eq!(nf(&shadowed, "q"), "zero");
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    // (the kernel knows the prelude's names as `Prim.…`)
    assert_eq!(nf(&src, "s"), "refl");
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.prim.is_some());
    // the prelude's declarations are not reported as the file's
    assert!(
        c.decls.iter().all(|d| d.name != "J" && d.name != "Id"),
        "{:?}",
        c.decls.iter().map(|d| &d.name).collect::<Vec<_>>()
    );
    // a file may declare its own `refl` (the cubical library does): it shadows the prelude's
    let src = format!("{NAT}\nabbrev refl : ℕ\nrefl = zero\nabbrev r : ℕ\nr = refl\n");
    assert_eq!(nf(&src, "r"), "zero");
    // and a file's `tr` that fails to SCOPE still shadows it: a later use is a use of the
    // rejected declaration, not silently of the prelude's
    let src = format!("{NAT}\nabbrev tr : ℕ → ℕ\ntr n = oops\nabbrev two : ℕ\ntwo = tr zero\n");
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let two = c.decls.iter().find(|d| d.name == "two").expect("two");
    assert_ne!(two.status, crate::session::Status::Admitted, "{two:?}");
    // likewise a data group named like the prelude's that fails to scope
    let src = format!(
        "{NAT}\ndata Id : Type 0 where\n  mk : Oops → Id\nabbrev x : Id {{0}} ℕ zero zero\nx = refl\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let x = c.decls.iter().find(|d| d.name == "x").expect("x");
    assert_ne!(x.status, crate::session::Status::Admitted, "{x:?}");
    // a file's own CONSTRUCTOR `refl` (of another family) hides the prelude's from then on
    // rather than overloading with it; `Prim.refl` still names it
    let src = format!(
        "{NAT}\ndata Foo : Type 0 where\n  refl : Foo\nabbrev x : Id {{0}} ℕ zero zero\nx = refl\nabbrev y : Id {{0}} ℕ zero zero\ny = Prim.refl\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let status = |n: &str| c.decls.iter().find(|d| d.name == n).expect(n).status;
    assert_ne!(status("x"), crate::session::Status::Admitted);
    assert_eq!(status("y"), crate::session::Status::Admitted);
    // `Prim.X` for an X the prelude lacks, and when a data type `Prim` of the file's own hides the path
    let (kind, msg) = first_error(&format!("{NAT}\nabbrev n : ℕ\nn = Prim.nope\n"), "n");
    assert_eq!(kind, "Scope", "{msg}");
    assert!(
        msg.contains("module `Prim` has no `nope` that can be named from here"),
        "{msg}"
    );
    let (kind, msg) = first_error(
        &format!(
            "pub {NAT}\npub data Prim : Type 0 where\n  mk : Prim\nabbrev pub p : Prim.Id {{0}} ℕ zero zero\np = Prim.refl\n"
        ),
        "p",
    );
    assert_eq!(kind, "Scope", "{msg}");
    assert!(
        msg.starts_with("`Prim.Id`: data type `Prim` has no constructor `Id`"),
        "{msg}"
    );
    // (so does a plain definition, which has no members. `Prim.Id` is then a projection from it.
    // Behind `package.` the prelude is reached)
    let (kind, msg) = first_error(
        &format!(
            "pub {NAT}\nabbrev pub Prim : ℕ\nPrim = zero\nabbrev pub p : Prim.Id {{0}} ℕ zero zero\np = Prim.refl\n"
        ),
        "p",
    );
    assert_eq!(kind, "ExpectedRecord", "{msg}");
    assert!(
        msg.starts_with("`.Id` projects from a record, but this has type `ℕ`"),
        "{msg}"
    );
    let src = format!(
        "pub {NAT}\nabbrev pub Prim : ℕ\nPrim = zero\nabbrev pub p : package.Prim.Id {{0}} ℕ zero zero\np = package.Prim.refl\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let p = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(p.status, crate::session::Status::Admitted, "{:?}", p.errors);
}

#[test]
fn indexed_elim_with_a_motive_more_shapes() {
    let src = format!(
        "{NAT}
-- a λ motive over index and scrutinee
abbrev J2 : (A : Type 0) → (a : A) → (P : (b : A) → Id {{0}} A a b → Type 0) → P a refl → (b : A) → (p : Id {{0}} A a b) → P b p
J2 A a P d b p = elim p as (λ b' q. P b' q) [ refl ↦ d ]

-- two indices, a compound (let-bound) scrutinee, a zero-constructor indexed family
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : {{n : ℕ}} → zero ≤ n
  s≤ : {{m n : ℕ}} → m ≤ n → suc m ≤ suc n

abbrev lower : (m : ℕ) → (n : ℕ) → m ≤ n → ℕ
lower m n e = elim e as (λ a b x. ℕ) [ z≤ ↦ zero | s≤ (k → h) ↦ suc h ]

abbrev mk : (n : ℕ) → zero ≤ n
mk n = z≤ {{n = n}}

abbrev viaLet : (n : ℕ) → ℕ
viaLet n = elim (mk n) as (λ a b x. ℕ) [ z≤ ↦ n | s≤ _ ↦ zero ]

data Bot : ℕ → Type 0 where

abbrev absurd : (A : Type 0) → (n : ℕ) → Bot n → A
absurd A n b = elim b as (λ m x. A) [ ]

abbrev l2 : ℕ
l2 = lower (suc (suc zero)) (suc (suc (suc zero))) (s≤ {{m = suc zero}} {{n = suc (suc zero)}} (s≤ {{m = zero}} {{n = suc zero}} (z≤ {{n = suc zero}})))

abbrev v3 : ℕ
v3 = viaLet (suc (suc (suc zero)))
"
    );
    assert_eq!(nf(&src, "l2"), "suc (suc zero)");
    assert_eq!(nf(&src, "v3"), "suc (suc (suc zero))");
    nf(&src, "J2");
    nf(&src, "absurd");
}

const VEC: &str = "
data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
";

#[test]
fn clauses_on_an_indexed_family_by_rule_two() {
    // the scrutinee's index is a distinct variable (n): the motive binds it, each case
    // instantiates it to the constructor's target, recursive calls go through the hypothesis
    // at the field's own index (matches §10.1 rule 2, matches §11.8)
    let src = format!(
        "{NAT}{VEC}
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

abbrev length : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
length nil = zero
length (cons x xs) = suc (length xs)

abbrev map : {{A B : Type 0}} {{n : ℕ}} → (A → B) → Vec A n → Vec B n
map f nil = nil
map {{B}} f (cons {{n}} x xs) = cons {{n = n}} (f x) (map {{B = B}} f xs)

abbrev append : {{A : Type 0}} {{m n : ℕ}} → Vec A m → Vec A n → Vec A (m + n)
append nil ys = ys
append {{n = n}} (cons {{n = k}} x xs) ys = cons {{n = k + n}} x (append {{n = n}} xs ys)

abbrev v2 : Vec ℕ (suc (suc zero))
v2 = cons {{n = suc zero}} (suc zero) (cons {{n = zero}} zero nil)

abbrev two : ℕ
two = suc (suc zero)

abbrev l : ℕ
l = length {{A = ℕ}} {{n = two + two}} (append {{A = ℕ}} {{m = two}} {{n = two}} v2 (map {{A = ℕ}} {{B = ℕ}} {{n = two}} suc v2))

abbrev m2 : Vec ℕ (suc (suc zero))
m2 = map {{A = ℕ}} {{B = ℕ}} {{n = two}} (λ k. suc (suc k)) v2
"
    );
    assert_eq!(nf(&src, "l"), "suc (suc (suc (suc zero)))");
    assert_eq!(
        nf(&src, "m2"),
        "cons {n = suc zero} (suc (suc (suc zero))) (cons {n = zero} (suc (suc zero)) nil)"
    );
}

#[test]
fn rule_two_boundaries() {
    // an index that is not a variable (vtail's suc n) takes index equations (matches §7.4, rule 3),
    // which the unifier discharges: the nil case is impossible, the cons case solved
    let src = format!(
        "{NAT}{VEC}\nabbrev vtail : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Vec A n\nvtail (cons x xs) = xs\nabbrev v1 : Vec ℕ (suc zero)\nv1 = vtail {{A = ℕ}} {{n = suc zero}} (cons {{n = suc zero}} zero (cons {{n = zero}} (suc zero) nil))\n"
    );
    assert_eq!(nf(&src, "v1"), "cons {n = zero} (suc zero) nil");
    // a written index argument in a recursive call must be the recursive field's own index
    let src = format!(
        "{NAT}{VEC}\nabbrev len : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nlen nil = zero\nlen (cons {{n}} x xs) = suc (len {{n = suc n}} xs)\n"
    );
    let (kind, msg) = first_error(&src, "len");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    let src = format!(
        "{NAT}{VEC}\nabbrev len : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nlen nil = zero\nlen (cons {{n}} x xs) = suc (len {{n = n}} xs)\nabbrev k : ℕ\nk = len {{A = ℕ}} {{n = suc zero}} (cons {{n = zero}} zero nil)\n"
    );
    assert_eq!(nf(&src, "k"), "suc zero");
    // an index determined by the match cannot be matched again (an inaccessible pattern)
    let src = format!(
        "{NAT}{VEC}\nabbrev hd : {{A : Type 0}} → (n : ℕ) → A → Vec A n → A\nhd zero d nil = d\nhd (suc k) d (cons x xs) = x\n"
    );
    // (n is split first — it is the leftmost column with a constructor in every clause — so by
    // the time v is split its index is the constructor zero / suc k, not a variable: rule 3,
    // whose unifier refutes the two absurd cases and accepts these two)
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    // an `elim` on a scrutinee at variable indices, under its motive
    let src = format!(
        "{NAT}{VEC}\nabbrev isNil : {{A : Type 0}} {{n : ℕ}} → Vec A n → Bool\nisNil v = elim v as (λ _ _. Bool) [ nil ↦ true | cons _ _ ↦ false ]\nabbrev b : Bool\nb = isNil {{A = ℕ}} {{n = zero}} nil\n"
    );
    assert_eq!(nf(&src, "b"), "true");
}

#[test]
fn rule_two_treats_a_determined_index_as_an_inaccessible_pattern() {
    // an elim chain whose index argument is NAMED: inside each case the name is the
    // constructor's target index, so the hypothesis is the function at the field
    let src = format!(
        "{NAT}{VEC}\nabbrev g : (n : ℕ) → Vec ℕ n → ℕ\ng n nil = n\ng n (cons {{n = k}} x xs) = g k xs\nabbrev t : ℕ\nt = g (suc zero) (cons {{n = zero}} zero nil)\n"
    );
    // g 1 (cons _ nil) = g 0 nil = (nil case: n, which is zero there) = 0
    assert_eq!(nf(&src, "t"), "zero");
    // a written pattern variable at the index column denotes that index (confirmation holds)
    let src = format!(
        "{NAT}{VEC}\nabbrev hd : {{A : Type 0}} → (n : ℕ) → Vec A n → A → A\nhd n nil d = d\nhd n (cons x xs) d = x\nabbrev idx : (n : ℕ) → Vec ℕ n → ℕ\nidx n nil = n\nidx n (cons x xs) = n\nabbrev i1 : ℕ\ni1 = idx (suc zero) (cons {{n = zero}} zero nil)\n"
    );
    // idx at cons: n is suc k = suc zero
    assert_eq!(nf(&src, "i1"), "suc zero");
    // a call under a rule-2 split
    let src = format!(
        "{NAT}{VEC}\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nabbrev sum : {{n : ℕ}} → Vec ℕ n → ℕ\nsum nil = zero\nsum (cons x xs) = x + sum xs\nabbrev s : ℕ\ns = sum {{n = suc (suc zero)}} (cons {{n = suc zero}} (suc zero) (cons {{n = zero}} (suc (suc zero)) nil))\n"
    );
    assert_eq!(nf(&src, "s"), "suc (suc (suc zero))");
    // a nested split on the field that is the recursive field's index: calls read its instance
    // index through that refinement
    let src = format!(
        "{NAT}{VEC}\nabbrev f : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nf nil = zero\nf (cons {{n = zero}} x xs) = f xs\nf (cons {{n = suc j}} x xs) = suc (f {{n = suc j}} xs)\nabbrev r : ℕ\nr = f {{A = ℕ}} {{n = suc (suc zero)}} (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))\n"
    );
    // f [0,0] (n=2): cons{n = suc zero} → suc (f {1} [0]) → cons {n = zero}: f xs = f nil = 0 → 1
    assert_eq!(nf(&src, "r"), "suc zero");
    // an inner split's hypothesis is reachable (the determined index is not generalized there)
    let src = format!(
        "{NAT}{VEC}\nabbrev sum2 : {{n : ℕ}} → Vec ℕ n → ℕ → ℕ\nsum2 nil m = m\nsum2 (cons {{n = k}} x xs) zero = x\nsum2 (cons {{n = k}} x xs) (suc m) = sum2 {{n = suc k}} (cons {{n = k}} x xs) m\nabbrev u : ℕ\nu = sum2 {{n = suc zero}} (cons {{n = zero}} (suc (suc zero)) nil) (suc (suc zero))\n"
    );
    assert_eq!(nf(&src, "u"), "suc (suc zero)");
    // an index that is a FIELD of an enclosing pattern: rule 3 (the field is re-bound with the
    // scrutinee and solved to the constructor's target by the unifier — usable in the body)
    let src = format!(
        "{NAT}{VEC}\ndata Sg (A : Type 0) : Type 0 where\n  sg : (n : ℕ) → Vec A n → Sg A\nabbrev size : {{A : Type 0}} → Sg A → ℕ\nsize (sg n nil) = n\nsize (sg n (cons x xs)) = suc n\nabbrev z : ℕ\nz = size {{A = ℕ}} (sg (suc zero) (cons {{n = zero}} zero nil))\n"
    );
    assert_eq!(nf(&src, "z"), "suc (suc zero)");
}

#[test]
fn rule_two_second_review_round() {
    // a written index pattern variable stays right under a NESTED split of the field its target
    // mentions (the definition is refreshed at the deeper split)
    let src = format!(
        "{NAT}{VEC}\nabbrev idx2 : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nidx2 {{n = m}} nil = m\nidx2 {{n = m}} (cons {{n = zero}} x xs) = m\nidx2 {{n = m}} (cons {{n = suc j}} x xs) = m\nabbrev i : ℕ\ni = idx2 {{A = ℕ}} {{n = suc zero}} (cons {{n = zero}} zero nil)\n"
    );
    assert_eq!(nf(&src, "i"), "suc zero");
    // a non-refining (named) elim leaves the index variable alone, like its scrutinee: entries
    // typed by it stay usable through an enclosing clause's hypothesis
    let src = format!(
        "{NAT}{VEC}\ndata L : Type 0 where\n  lnil : L\n  lcons : ℕ → L → L\nabbrev f : {{n : ℕ}} → Vec ℕ n → Vec ℕ n → L → ℕ\nf v w lnil = zero\nf {{n}} v w (lcons k ks) = elim w as (λ _ _. ℕ) [ nil ↦ f {{n = n}} v v ks | cons _ _ ↦ zero ]\nabbrev z : ℕ\nz = f {{n = zero}} nil nil (lcons zero lnil)\n"
    );
    assert_eq!(nf(&src, "z"), "zero");
    // a recursive field at a COMPUTED index is fine (only targets need to be constructor forms)
    let src = format!(
        "{NAT}\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\ndata T : ℕ → Type 0 where\n  tl : T zero\n  tn : {{k : ℕ}} → T (k + k) → T (suc k)\nabbrev depth : {{n : ℕ}} → T n → ℕ\ndepth tl = zero\ndepth (tn t) = suc (depth t)\nabbrev d : ℕ\nd = depth {{n = suc zero}} (tn {{k = zero}} tl)\n"
    );
    assert_eq!(nf(&src, "d"), "suc zero");
    // a target index through a definition unfolds to its constructor form
    let src = format!(
        "{NAT}\nabbrev one : ℕ\none = suc zero\ndata U : ℕ → Type 0 where\n  u0 : U zero\n  u1 : U one\nabbrev tag : {{n : ℕ}} → U n → ℕ\ntag u0 = zero\ntag u1 = one\nabbrev w : ℕ\nw = tag {{n = suc zero}} u1\n"
    );
    assert_eq!(nf(&src, "w"), "suc zero");
    // `elim e [ ]` on an empty indexed family at a variable index
    let src = format!(
        "{NAT}\ndata E : ℕ → Type 0 where\nabbrev abort : {{n : ℕ}} → E n → ℕ\nabort e = elim e [ ]\n"
    );
    nf(&src, "abort");
    // the clause that is told for a missing case pastes: a determined index is no constructor's form in it
    let src = format!(
        "{NAT}{VEC}\nabbrev g : {{A : Type 0}} {{n : ℕ}} → Vec A n → Bool → ℕ\ng nil b = zero\ng (cons x xs) true = zero\n"
    );
    let (kind, msg) = first_error(&src, "g");
    assert_eq!(kind, "MissingCases", "{msg}");
    let [clause] = &super::told_to_write(&msg)[..] else {
        panic!("{msg}")
    };
    nf(&format!("{src}{clause}zero\n"), "g");
}

#[test]
fn a_determined_index_whose_target_is_a_parameter_split_later() {
    // E2's ea has target index n, a parameter that a deeper split refines:
    // the index `m` follows it there
    let src = format!(
        "{NAT}\ndata E2 (n : ℕ) : ℕ → Type 0 where\n  ea : E2 n n\n  eb : E2 n (suc n)\nabbrev f : (n : ℕ) → (m : ℕ) → E2 n m → ℕ\nf zero m ea = m\nf (suc k) m ea = m\nf n m eb = m\nabbrev v : ℕ\nv = f (suc zero) (suc (suc zero)) eb\nabbrev u : ℕ\nu = f (suc zero) (suc zero) ea\n"
    );
    assert_eq!(nf(&src, "v"), "suc (suc zero)");
    assert_eq!(nf(&src, "u"), "suc zero");
}

#[test]
fn determined_indices_follow_deeper_splits() {
    // an index that a split determines follows every deeper split, so it never names
    // a variable that a later split bound again, refined, or determined.
    // Id's target index is its parameter a; the Bool split after it generalizes A and a (matches §10.1
    // (a)), and b must follow them: clause 2's body b is then a : A as re-bound there.
    let src = format!(
        "{NAT}
abbrev pick : (A : Type 0) → (a : A) → (b : A) → Id {{0}} A a b → Bool → A
pick A a b refl true = a
pick A a b refl false = b

abbrev p : ℕ
p = pick ℕ (suc zero) (suc zero) refl false
"
    );
    assert_eq!(nf(&src, "p"), "suc zero");
    // Ω re-binding with ℕ-typed parameters, and a recursive call past the determined column
    let src = format!(
        "{NAT}
data E2 (n : ℕ) : ℕ → Type 0 where
  ea : E2 n n
  eb : E2 n (suc n)

abbrev f : (n : ℕ) → (m : ℕ) → E2 n m → ℕ → ℕ
f n m ea zero = m
f n m ea (suc j) = f n m ea j
f n m eb c = m

abbrev u : ℕ
u = f (suc zero) (suc zero) ea (suc (suc zero))
"
    );
    assert_eq!(nf(&src, "u"), "suc zero");
    // determination by a LATER rule-2 split (on the Vec, index n): m := n must become zero /
    // suc k with it — observed intensionally through idv's implicit index
    let src = format!(
        "{NAT}{VEC}
data E2 (n : ℕ) : ℕ → Type 0 where
  ea : E2 n n
  eb : E2 n (suc n)

abbrev idv : {{k : ℕ}} → Vec ℕ k → Vec ℕ k
idv v = v

abbrev g : (n : ℕ) → (m : ℕ) → E2 n m → Vec ℕ n → Vec ℕ m
g n m ea nil = idv {{k = m}} nil
g n m ea (cons {{n = k}} x xs) = idv {{k = m}} (cons {{n = k}} x xs)
g n m eb v = elim v as (λ n' v'. Vec ℕ (suc n')) [ nil ↦ cons {{n = zero}} zero nil | cons {{n = k}} x xs ↦ cons {{n = suc k}} x (cons {{n = k}} x xs) ]

abbrev w : Vec ℕ (suc zero)
w = g (suc zero) (suc zero) ea (cons {{n = zero}} (suc (suc zero)) nil)
"
    );
    assert_eq!(nf(&src, "w"), "cons {n = zero} (suc (suc zero)) nil");
    // through an `elim [ … ]` standing for the last argument it is refused: `n` is bound outside that form, where nothing is solved
    let src2 = src
        .replace(
            "g n m ea nil = idv {k = m} nil\ng n m ea (cons {n = k} x xs) = idv {k = m} (cons {n = k} x xs)",
            "g n m ea = elim [ nil ↦ idv {k = m} nil | cons {n = k} x xs ↦ idv {k = m} (cons {n = k} x xs) ]",
        )
        .replace("g n m eb v = elim v as", "g n m eb = λ v. elim v as");
    assert_ne!(src2, src);
    assert_eq!(first_error(&src2, "g").0, "IndexEquationNotSolved");
    // the re-definition's TYPE follows too: F's index is of the parameter type B, which the ℕ
    // split generalizes; b := a must be re-defined at the re-bound B (at the old one the kernel
    // would reject the let, and clause 2's body a : B would not meet the goal)
    let src = format!(
        "{NAT}
data F (A : Type 0) : A → Type 0 where
  mk : (a : A) → F A a

abbrev w : (B : Type 0) → (b : B) → F B b → ℕ → B
w B b (mk a) zero = b
w B b (mk a) (suc k) = a

abbrev x : ℕ
x = w ℕ (suc zero) (mk (suc zero)) (suc zero)
abbrev y : ℕ
y = w ℕ (suc zero) (mk (suc zero)) zero
"
    );
    assert_eq!(nf(&src, "x"), "suc zero");
    assert_eq!(nf(&src, "y"), "suc zero");
    // a determined index typed by ANOTHER determined index: j : Fin n with n determined by the
    // nested split on the field i (column order puts n's re-definition first)
    let src = format!(
        "{NAT}
data Fin : ℕ → Type 0 where
  fz : {{n : ℕ}} → Fin (suc n)
  fs : {{n : ℕ}} → Fin n → Fin (suc n)

data W (n : ℕ) : Fin n → Type 0 where
  w : (i : Fin n) → W n i

abbrev h : (n : ℕ) → (j : Fin n) → W n j → ℕ
h n j (w fz) = zero
h n j (w (fs i)) = suc zero

abbrev a : ℕ
a = h (suc (suc zero)) (fs {{n = suc zero}} (fz {{n = zero}})) (w (fs {{n = suc zero}} (fz {{n = zero}})))
"
    );
    assert_eq!(nf(&src, "a"), "suc zero");
    // two indices, the second's type mentioning a parameter that a nested ℕ split on a field
    // re-binds (depth's A): the List index must be re-defined at List of the re-bound A
    let src = format!(
        "{NAT}
data List (A : Type 0) : Type 0 where
  lnil : List A
  lcons : A → List A → List A

data Sized (A : Type 0) : ℕ → List A → Type 0 where
  snil : Sized A zero lnil
  scons : {{n : ℕ}} → (a : A) → {{l : List A}} → Sized A n l → Sized A (suc n) (lcons a l)

abbrev depth : {{A : Type 0}} → {{n : ℕ}} → {{l : List A}} → Sized A n l → ℕ
depth snil = zero
depth (scons {{n = zero}} a s) = suc zero
depth (scons {{n = suc k}} a s) = suc (suc zero)

abbrev d : ℕ
d = depth {{A = ℕ}} {{n = suc (suc zero)}} {{l = lcons zero (lcons zero lnil)}} (scons {{n = suc zero}} zero {{l = lcons zero lnil}} (scons {{n = zero}} zero {{l = lnil}} snil))
"
    );
    assert_eq!(nf(&src, "d"), "suc (suc zero)");
}

#[test]
fn index_columns_type_later_call_arguments() {
    // (matches §11.8) at a node's index columns the hypothesis is AT the recursive field's
    // instance indices, and every later argument of the call is typed with those in place: here
    // i's type Fin n is read at n := the field's index, so the written {{i = j}} fits
    let src = format!(
        "{NAT}
data Fin : ℕ → Type 0 where
  fz : {{n : ℕ}} → Fin (suc n)
  fs : {{n : ℕ}} → Fin n → Fin (suc n)

data T : (n : ℕ) → Fin n → Type 0 where
  leaf : T (suc zero) (fz {{n = zero}})
  node : {{n : ℕ}} → {{i : Fin n}} → T n i → T (suc n) (fs {{n = n}} i)

abbrev size : {{n : ℕ}} → {{i : Fin n}} → T n i → ℕ
size leaf = zero
size (node {{i = j}} t) = suc (size {{i = j}} t)

abbrev s : ℕ
s = size {{n = suc (suc zero)}} {{i = fs {{n = suc zero}} (fz {{n = zero}})}} (node {{n = suc zero}} {{i = fz {{n = zero}}}} leaf)
"
    );
    assert_eq!(nf(&src, "s"), "suc zero");
    // a hole in such an argument is a reported goal — the hypothesis takes no index, so the call
    // is still it — and not something the kernel is asked about (its goal is Fin n AT the field's
    // index)
    let held = src.replace("suc (size {i = j} t)", "suc (size {i = {! j !}} t)");
    let (status, goals, errors, goal) = antt_terms::with_large_stack(move |_| {
        let c = check_file(&held, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "size").expect("size");
        (
            format!("{:?}", d.status),
            d.goals.len(),
            d.errors.len(),
            d.goals
                .first()
                .and_then(|g| g.goal.as_ref().map(|s| s.glued.clone()))
                .unwrap_or_default(),
        )
    });
    assert_eq!((status.as_str(), goals, errors), ("HasHoles", 1, 0));
    assert_eq!(goal, "Fin n'", "{goal}");
    // a KEPT argument at a column an enclosing split determined (E2's m ≔ n, with n the Vec's
    // index): the hypothesis is at the field's index k there, so `g k k ea xs` is it — and the
    // other kept argument `ea` is typed at those indices; `suc k` at m is not the hypothesis
    let src = format!(
        "{NAT}{VEC}
data E2 (n : ℕ) : ℕ → Type 0 where
  ea : E2 n n
  eb : E2 n (suc n)

abbrev g : (n : ℕ) → (m : ℕ) → E2 n m → Vec ℕ n → ℕ
g n m ea nil = zero
g n m ea (cons {{n = k}} x xs) = suc (g k k ea xs)
g n m eb v = zero

abbrev two : ℕ
two = g (suc (suc zero)) (suc (suc zero)) ea (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))
"
    );
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    let (kind, msg) = first_error(&src.replace("g k k ea xs", "g k (suc k) ea xs"), "g");
    assert_eq!(kind, "TypeMismatch", "{msg}");
    // S is indexed by the vector, so `mk`'s field is one with the argument `w`: the pattern is written at `w`, where the call's `xs` is seen
    // to be a part of it
    let src = format!(
        "{NAT}{VEC}
data S (n : ℕ) : Vec ℕ n → Type 0 where
  mk : (v : Vec ℕ n) → S n v

abbrev g : (n : ℕ) → (w : Vec ℕ n) → S n w → ℕ
g n nil (mk nil) = zero
g n (cons {{n = k}} x xs) (mk (cons y ys)) = suc (g k xs (mk xs))

abbrev v2 : Vec ℕ (suc (suc zero))
v2 = cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)
abbrev a : ℕ
a = g (suc (suc zero)) v2 (mk v2)
"
    );
    assert_eq!(nf(&src, "a"), "suc (suc zero)");
    // with the pattern at `mk`'s field alone the split is still of `w`, whose own pattern is then a bare name: no descent is seen
    let at_the_field = src
        .replace("g n nil (mk nil) = zero", "g n w (mk nil) = zero")
        .replace(
            "g n (cons {n = k} x xs) (mk (cons y ys)) =",
            "g n w (mk (cons {n = k} x xs)) =",
        );
    assert_ne!(at_the_field, src);
    assert_eq!(first_error(&at_the_field, "g").0, "NotStructural");
}

#[test]
fn index_equations_are_solved() {
    // matches §7.4 rule 3 with its unifier: vtail / vhead in their natural form — the nil case is
    // refuted (zero against suc: conflict through ℕ.no_confusion), the cons case solved
    // (injectivity at suc, then the index and the scrutinee solved by J') — and they compute
    let src = format!(
        "{NAT}{VEC}
abbrev vtail : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Vec A n
vtail (cons x xs) = xs

abbrev vhead : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
vhead (cons x xs) = x

abbrev t : Vec ℕ (suc zero)
t = vtail {{A = ℕ}} {{n = suc zero}} (cons {{n = suc zero}} zero (cons {{n = zero}} (suc zero) nil))
abbrev h : ℕ
h = vhead {{A = ℕ}} {{n = zero}} t
"
    );
    assert_eq!(nf(&src, "t"), "cons {n = zero} (suc zero) nil");
    assert_eq!(nf(&src, "h"), "suc zero");
    // the solved index is usable in the body: {n} IS the field m there
    let src2 = src.replace("vhead (cons x xs) = x", "vhead {n} (cons {n = m} x xs) = x");
    assert_eq!(nf(&src2, "h"), "suc zero");
    // a clause written for the refuted case is refused
    let (kind, msg) = first_error(
        &src.replace(
            "vtail (cons x xs) = xs",
            "vtail nil = nil\nvtail (cons x xs) = xs",
        ),
        "vtail",
    );
    assert_eq!(kind, "UnreachableClause", "{msg}");
    assert!(msg.contains("can never apply"), "{msg}");
    // two indices: lz's case refuted (suc m against zero), ls's solved (m ≔ m', n ≔ suc n')
    let src = format!(
        "{NAT}
data LE : ℕ → ℕ → Type 0 where
  lz : {{n : ℕ}} → LE zero n
  ls : {{m n : ℕ}} → LE m n → LE (suc m) (suc n)

abbrev g : (m n : ℕ) → LE (suc m) n → ℕ
g m n (ls p) = m

abbrev w : ℕ
w = g zero (suc zero) (ls {{m = zero}} {{n = zero}} (lz {{n = zero}}))
"
    );
    assert_eq!(nf(&src, "w"), "zero");
    // a structural call through a rule-3 match: the hypothesis takes Ω — its index part (here
    // the written n := m and the field) — and then the equations, discharged by refl since the
    // call is at the field's own indices …
    let src = format!(
        "{NAT}
data D : ℕ → Type 0 where
  d0 : D (suc zero)
  ds : {{m : ℕ}} → D (suc m) → D (suc (suc m))

abbrev depth : (n : ℕ) → D (suc n) → ℕ
depth n d0 = zero
depth n (ds {{m}} x) = suc (depth m x)
abbrev two : ℕ
two = depth (suc zero) (ds {{m = zero}} d0)
"
    );
    assert_eq!(nf(&src, "two"), "suc zero");
    // … not at them, the equations do not hold by refl and the call is refused
    let (kind, msg) = first_error(
        &src.replace("= suc (depth m x)", "= suc (depth n x)"),
        "depth",
    );
    assert!(
        kind == "NotStructural" || kind == "TypeMismatch" || kind.starts_with("KernelRejected"),
        "{kind}: {msg}"
    );
    // from inside a tail elim (the equations come right after the node's own Ω, before the
    // arguments the elim chain introduces); an indexed wrapper (a kept implicit column stated
    // at the read-off member); a member standing in ANOTHER column's pattern; a member that
    // unification defined, read through its definition
    let src = format!(
        "{NAT}{VEC}
data D : ℕ → Type 0 where
  d0 : D (suc zero)
  ds : {{m : ℕ}} → D (suc m) → D (suc (suc m))
abbrev f3 : (n : ℕ) → D (suc n) → ℕ → ℕ
f3 n d0 = elim [ zero ↦ zero | suc k ↦ k ]
f3 n (ds {{m}} x) = elim [ zero ↦ zero | suc k ↦ suc (f3 m x k) ]
data BV : ℕ → Type 0 where
  bv : {{k : ℕ}} → Vec ℕ k → BV k
abbrev lenbv : {{n : ℕ}} → BV n → ℕ
lenbv (bv {{k}} nil) = zero
lenbv (bv {{k}} (cons {{n = m}} x xs)) = suc (lenbv {{n = m}} (bv {{k = m}} xs))
data IW : ℕ → Type 0 where
  iw : (k : ℕ) → IW k
abbrev giw : {{n : ℕ}} → IW n → Vec ℕ n → ℕ
giw (iw k) nil = zero
giw (iw k) (cons {{n = m}} x xs) = suc (giw {{n = m}} (iw m) xs)
data W : Type 0 where
  wrap : ℕ → W
abbrev unw : W → ℕ
unw (wrap k) = k
data E : ℕ → Type 0 where
  ez : {{n : ℕ}} → E n
  es : {{n : ℕ}} → E n → E n
abbrev ge : {{n : ℕ}} → E n → ℕ
ge ez = zero
ge (es x) = suc (ge x)
abbrev gw : (w : W) → E (unw w) → ℕ
gw w e = ge e
abbrev t43 : ℕ
t43 = f3 (suc zero) (ds {{m = zero}} d0) (suc (suc zero))
abbrev tbv : ℕ
tbv = lenbv {{n = suc (suc zero)}} (bv {{k = suc (suc zero)}} (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)))
abbrev tiw : ℕ
tiw = giw {{n = suc zero}} (iw (suc zero)) (cons {{n = zero}} zero nil)
abbrev tgw : ℕ
tgw = gw (wrap zero) (es {{n = zero}} (es {{n = zero}} (ez {{n = zero}})))
"
    );
    assert_eq!(nf(&src, "t43"), "suc zero");
    assert_eq!(nf(&src, "tbv"), "suc (suc zero)");
    assert_eq!(nf(&src, "tiw"), "suc zero");
    assert_eq!(nf(&src, "tgw"), "suc (suc zero)");
    // a nested one: the index part (bv's n and the vector) is read off the call's argument
    let src = format!(
        "{NAT}{VEC}
data BoxV : Type 0 where
  bv : {{n : ℕ}} → Vec ℕ n → BoxV
abbrev lenb : BoxV → ℕ
lenb (bv nil) = zero
lenb (bv (cons {{n = m}} x xs)) = suc (lenb (bv {{n = m}} xs))
abbrev l2 : ℕ
l2 = lenb (bv {{n = suc (suc zero)}} (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)))
"
    );
    assert_eq!(nf(&src, "l2"), "suc (suc zero)");
    // below a match whose equations were all solved, everything is as under rules 1 and 2: a
    // structural call through a deeper node, a later implicit argument inserted, a tail elim
    let src = format!(
        "{NAT}data Bool : Type 0 where
  true false : Bool

data T1 : ℕ → Type 0 where
  mk : Bool → T1 (suc zero)

abbrev f : T1 (suc zero) → ℕ → ℕ
f (mk b) zero = zero
f (mk b) (suc m) = suc (f (mk b) m)
abbrev g : T1 (suc zero) → Bool → ℕ
g (mk b) = elim [ true ↦ zero | false ↦ suc zero ]
abbrev three : ℕ
three = f (mk true) (suc (suc (suc zero)))
abbrev v : ℕ
v = g (mk true) false
"
    );
    assert_eq!(nf(&src, "three"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "v"), "suc zero");
}

#[test]
fn conflict_and_injectivity_corner_cases() {
    // the universe padding R⁺ = Unit → R: an index type one universe above the goal's
    let src = format!(
        "{NAT}
data U : Type 1 where
  u0 u1 : U
data P : U → Type 1 where
  p0 : P u0
  p1 : P u1
abbrev g : P u1 → ℕ
g p1 = suc zero
abbrev n1 : ℕ
n1 = g p1
"
    );
    assert_eq!(nf(&src, "n1"), "suc zero");
    // zipWith: the second vector is matched at the index the first match determined (rule 3
    // below rule 2), the recursive call goes through the rule-2 node above
    let src = format!(
        "{NAT}{VEC}
abbrev zipWith : {{A B C : Type 0}} {{n : ℕ}} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f nil nil = nil
zipWith {{A}} {{B}} {{C}} f (cons {{n = m}} x xs) (cons {{n = m'}} y ys) = cons {{n = m}} (f x y) (zipWith {{A = A}} {{B = B}} {{C = C}} {{n = m}} f xs ys)
abbrev hd2 : ℕ
hd2 = elim (zipWith {{A = ℕ}} {{B = ℕ}} {{C = ℕ}} {{n = suc zero}} (λ a b. suc a) (cons {{n = zero}} (suc zero) nil) (cons {{n = zero}} zero nil)) as (λ _ _. ℕ) [ nil ↦ zero | cons h _ ↦ h ]
"
    );
    assert_eq!(nf(&src, "hd2"), "suc (suc zero)");
    // an equation that solves an OUTER implicit (k ≔ zero), and a lemma ABOUT a Vec A (suc n)
    // (the scrutinee equation refines the goal)
    let src = format!(
        "{NAT}{VEC}
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : {{n : ℕ}} → zero ≤ n
  s≤ : {{m n : ℕ}} → m ≤ n → suc m ≤ suc n
abbrev inv : {{k j : ℕ}} → k ≤ suc j → ℕ
inv {{k}} z≤ = k
inv (s≤ p) = suc zero
abbrev i0 : ℕ
i0 = inv {{k = zero}} {{j = suc zero}} (z≤ {{n = suc (suc zero)}})

data IsCons (A : Type 0) : (n : ℕ) → Vec A n → Type 0 where
  isCons : {{n : ℕ}} → (x : A) → (xs : Vec A n) → IsCons A (suc n) (cons {{n = n}} x xs)
abbrev lemma : {{A : Type 0}} {{n : ℕ}} → (v : Vec A (suc n)) → IsCons A (suc n) v
lemma (cons {{n = m}} x xs) = isCons {{n = m}} x xs
"
    );
    assert_eq!(nf(&src, "i0"), "zero");
}

#[test]
fn solutions_compose_across_steps() {
    // m ≔ a by the first equation, then a ≔ zero by the second: the body's `m` must be
    // zero, not the stale `a`
    let src = format!(
        "{NAT}
data Eq (A : Type 0) : A → A → Type 0 where
  rfl : (a : A) → Eq A a a
abbrev idp : (n : ℕ) → Id {{0}} ℕ n n
idp n = refl
abbrev f : (m : ℕ) → Eq ℕ m zero → Id {{0}} ℕ m m
f m (rfl a) = idp m
abbrev g : (m : ℕ) → Eq ℕ m zero → Id {{0}} ℕ m m
g m (rfl a) = idp a
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    // … and across an injectivity step in between (m ≔ a, then suc a against suc (suc zero):
    // injectivity, then a ≔ suc zero)
    let src = format!(
        "{NAT}
data D2 : ℕ → ℕ → Type 0 where
  mk : (a : ℕ) → D2 a (suc a)
abbrev f : (m : ℕ) → D2 m (suc (suc zero)) → Id {{0}} ℕ m (suc zero)
f m (mk a) = refl
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    // not a cycle: the flexible k'' occurs in an EARLIER index of the scrutinee's type,
    // so the folded transport of the later component mentions it — the occurs check reads the
    // unfolded term
    let src = format!(
        "{NAT}infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
data T2 : ℕ → ℕ → Type 0 where
  c : (a b : ℕ) → T2 a b
abbrev f : (k : ℕ) → T2 (suc k) k → ℕ
f k (c a b) = a + b
abbrev x : ℕ
x = f (suc zero) (c (suc (suc zero)) (suc zero))
"
    );
    assert_eq!(nf(&src, "x"), "suc (suc (suc zero))");
    // an aliased index type (a definition unfolding to the data type) on both paths
    let src = format!(
        "{NAT}
abbrev Nat : Type 0
Nat = ℕ
data VV : Nat → Type 0 where
  vn : VV zero
  vc : (k : Nat) → VV (suc k)
abbrev p : VV (suc zero) → Nat
p (vc k) = k
abbrev one : ℕ
one = suc (p (vc zero))
"
    );
    assert_eq!(nf(&src, "one"), "suc zero");
}

#[test]
fn splits_below_a_solved_match() {
    // what a match solved leaves the context, and a deeper split does not generalize it again: a nested
    // pattern on the vector's tail, a later Bool argument, a second vector, a Bool inside, the
    // diagonal constructor, two arguments at the same solved index, a named determined index
    let src = format!(
        "{NAT}{VEC}data Bool : Type 0 where
  true false : Bool

abbrev vsecond : {{A : Type 0}} {{n : ℕ}} → Vec A (suc (suc n)) → A
vsecond (cons x (cons y ys)) = y

abbrev vht : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Bool → A
vht (cons x xs) true = x
vht (cons x xs) false = x

abbrev vlast2 : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
vlast2 (cons x nil) = x
vlast2 (cons x (cons y ys)) = y

abbrev fb : {{n : ℕ}} → Vec Bool (suc n) → ℕ
fb (cons true xs) = zero
fb (cons false xs) = suc zero

abbrev heads : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Vec A (suc n) → A
heads (cons x xs) (cons y ys) = x

data Diag : ℕ → ℕ → Type 0 where
  dd : {{k : ℕ}} → Diag k k
abbrev fd : (a : ℕ) → Diag a zero → Vec ℕ a
fd a dd = nil
abbrev gd : (a : ℕ) → Diag a zero → ℕ
gd a dd = a

data T : ℕ → Type 0 where
  t1 : {{m : ℕ}} → T (suc m)
abbrev ft : {{n : ℕ}} → T (suc n) → T (suc n) → ℕ
ft t1 t1 = zero

abbrev zipK : {{A B C : Type 0}} {{n : ℕ}} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipK f nil nil = nil
zipK {{A}} {{B}} {{C}} {{n = k}} f (cons {{n = m}} x xs) (cons {{n = m'}} y ys) = cons {{n = m}} (f x y) (zipK {{A = A}} {{B = B}} {{C = C}} {{n = m}} f xs ys)

abbrev s : ℕ
s = vsecond {{A = ℕ}} {{n = zero}} (cons {{n = suc zero}} zero (cons {{n = zero}} (suc zero) nil))
abbrev t7 : ℕ
t7 = vht {{A = ℕ}} {{n = zero}} (cons {{n = zero}} (suc zero) nil) false
abbrev l2 : ℕ
l2 = vlast2 {{A = ℕ}} {{n = suc zero}} (cons {{n = suc zero}} zero (cons {{n = zero}} (suc (suc zero)) nil))
abbrev g0 : ℕ
g0 = gd zero (dd {{k = zero}})
"
    );
    assert_eq!(nf(&src, "s"), "suc zero");
    assert_eq!(nf(&src, "t7"), "suc zero");
    assert_eq!(nf(&src, "l2"), "suc (suc zero)");
    assert_eq!(nf(&src, "g0"), "zero");
    // a field solved to a NON-form (i ≔ suc m) under a deeper split that
    // determines what the solution mentions (m ≔ zero): the solution follows
    let src = format!(
        "{NAT}infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
data W : ℕ → Type 0 where
  w : {{i : ℕ}} → W i
data D : ℕ → Type 0 where
  dz : D zero
  ds : {{p : ℕ}} → D (suc p)
abbrev g : (m : ℕ) → W (suc m) → D m → ℕ
g m (w {{i = i}}) dz = i
g m (w {{i = i}}) (ds {{p = p}}) = i + p
abbrev g1 : ℕ
g1 = g zero (w {{i = suc zero}}) dz
"
    );
    assert_eq!(nf(&src, "g1"), "suc zero");
}

#[test]
fn an_argument_that_no_constructor_fits_is_dismissed_by_an_absurd_clause() {
    // matches §4.8: `lookup nil i` has i : Fin zero, which no constructor of Fin builds. antt does not search a case's
    // arguments for one of an empty type, so the text says so, by an absurd clause
    let src = format!(
        "{NAT}{VEC}
data Fin : ℕ → Type 0 where
  fz : {{n : ℕ}} → Fin (suc n)
  fs : {{n : ℕ}} → Fin n → Fin (suc n)
abbrev lookup : {{A : Type 0}} {{n : ℕ}} → Vec A n → Fin n → A
lookup nil i = elim i [ ]
lookup (cons x xs) fz = x
lookup {{A}} (cons {{n = m}} x xs) (fs {{n = m'}} i) = lookup {{A = A}} {{n = m}} xs i
abbrev v : Vec ℕ (suc (suc zero))
v = cons {{n = suc zero}} (suc zero) (cons {{n = zero}} (suc (suc zero)) nil)
abbrev l1 : ℕ
l1 = lookup {{A = ℕ}} {{n = suc (suc zero)}} v (fs {{n = suc zero}} (fz {{n = zero}}))
abbrev l0 : ℕ
l0 = lookup {{A = ℕ}} {{n = suc (suc zero)}} v (fz {{n = suc zero}})
"
    );
    assert_eq!(nf(&src, "l1"), "suc (suc zero)");
    assert_eq!(nf(&src, "l0"), "suc zero");
    // with the Fin first no such clause is wanted (the vector's split is then below a solved match)
    let src2 = src
        .replace("lookup nil i = elim i [ ]\n", "")
        .replace(
            "abbrev lookup : {A : Type 0} {n : ℕ} → Vec A n → Fin n → A",
            "abbrev lookup : {A : Type 0} {n : ℕ} → Fin n → Vec A n → A",
        )
        .replace("lookup (cons x xs) fz = x", "lookup fz (cons x xs) = x")
        .replace(
            "lookup {A} (cons {n = m} x xs) (fs {n = m'} i) = lookup {A = A} {n = m} xs i",
            "lookup {A} (fs {n = m'} i) (cons {n = m} x xs) = lookup {A = A} {n = m} i xs",
        )
        .replace(
            "v (fs {n = suc zero} (fz {n = zero}))",
            "(fs {n = suc zero} (fz {n = zero})) v",
        )
        .replace("v (fz {n = suc zero})", "(fz {n = suc zero}) v");
    assert_eq!(nf(&src2, "l1"), "suc (suc zero)");
    // a genuinely missing case at an inhabited index is still asked for
    let (kind, msg) = first_error(
        &src.replace(
            "lookup (cons x xs) fz = x
",
            "",
        ),
        "lookup",
    );
    assert_eq!(kind, "MissingCases", "{msg}");
}

#[test]
fn inaccessible_patterns() {
    // a constructor pattern written where a match above determined (rule 2) or solved (rule 3)
    // the variable is checked against that shape instead of split on: the same constructor's
    // sub-patterns constrain the shape's variables (`suc k` at n ≔ suc m binds k to m), a
    // different one means the clause does not apply there, a solved field (`{n = zero}`) too
    let src = format!(
        "{NAT}{VEC}
abbrev f : (n : ℕ) → Vec ℕ n → ℕ
f n nil = n
f (suc k) (cons x xs) = k

abbrev g : {{n : ℕ}} → Vec Bool (suc n) → ℕ
g {{n}} (cons true xs) = n
g {{n = suc k}} (cons false xs) = k
g {{n = zero}} (cons false xs) = zero

abbrev h : {{A : Type 0}} → Vec A (suc zero) → A
h (cons {{n = zero}} x xs) = x

abbrev t1 : ℕ
t1 = f (suc (suc zero)) (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))
abbrev t2 : ℕ
t2 = g {{n = suc zero}} (cons {{n = suc zero}} false (cons {{n = zero}} true nil))
abbrev t3 : ℕ
t3 = h {{A = ℕ}} (cons {{n = zero}} (suc zero) nil)
"
    );
    assert_eq!(nf(&src, "t1"), "suc zero");
    assert_eq!(nf(&src, "t2"), "zero");
    assert_eq!(nf(&src, "t3"), "suc zero");
    // the determined position's shape keeps up with a split of what it mentions (m
    // split first here); a name bound through it to a value another pattern of the clause then
    // matches DENOTES that constructor form (a let-definition at the leaf: `j` is
    // `suc i`); two constructor patterns landing on one variable are refused cleanly; `_` at a
    // compound determined term is fine; an under-applied constructor there is an arity error
    let src2 = format!(
        "{NAT}{VEC}data T2 : ℕ → Type 0 where
  t2 : T2 (suc (suc zero))
abbrev fb : (n : ℕ) → Vec ℕ n → ℕ
fb n nil = zero
fb (suc (suc j)) (cons {{n = suc i}} x xs) = j
fb n (cons {{n = zero}} x xs) = zero
abbrev fanon : {{n : ℕ}} → T2 n → Bool → ℕ
fanon {{n = suc _}} t2 true = zero
fanon t2 false = zero
abbrev x2 : ℕ
x2 = fb (suc (suc zero)) (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))
"
    );
    assert_eq!(nf(&src2, "x2"), "zero");
    let src3 = format!(
        "{NAT}{VEC}
abbrev fa : (n : ℕ) → Vec ℕ n → ℕ
fa n nil = zero
fa (suc j) (cons {{n = zero}} x xs) = j
fa (suc j) (cons {{n = suc i}} x xs) = j
abbrev x3 : ℕ
x3 = fa (suc (suc zero)) (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))
"
    );
    // j ≔ suc i with i = zero
    assert_eq!(nf(&src3, "x3"), "suc zero");
    let (kind, msg) = first_error(
        &format!(
            "{NAT}{VEC}
abbrev fe : {{n : ℕ}} → Vec ℕ n → Bool → ℕ
fe nil b = zero
fe {{n = suc}} (cons x xs) true = x
fe (cons x xs) false = x
"
        ),
        "fe",
    );
    assert_eq!(kind, "ConstructorArity", "{msg}");
    // a constructor the position can never be: the clause never applies, and is unreachable
    let (kind, msg) = first_error(
        &src.replace(
            "h (cons {n = zero} x xs) = x",
            "h (cons {n = zero} x xs) = x
h (cons {n = suc j} x xs) = x",
        ),
        "h",
    );
    assert_eq!(kind, "UnreachableClause", "{msg}");
    // a variable cannot name a compound determined term
    let (kind, msg) = first_error(
        &format!(
            "{NAT}{VEC}
abbrev k2 : (n : ℕ) → Vec ℕ (suc n) → ℕ
k2 (suc j) (cons {{n = suc i}} x (cons y ys)) = i
"
        ),
        "k2",
    );
    assert!(
        kind == "NotYetSupported" || kind == "MissingCases",
        "{kind}: {msg}"
    );
}

/// matches §7's residue simplification also computes the projections of
/// §6.7's tail helpers at `refl`: after an inversion through a constructor whose dependent
/// fields have two or more fields after them, the hole's goal and context name the fields, not
/// `(A.tail_amk_0 … refl).i`. (`out m` is stuck on the variable `m`, so `k`'s type depends on it. Fields typed
/// `F n` and `F m` with `abbrev F x = ℕ` only mention the field before, and get no helper.)
#[test]
fn inversion_through_a_tail_helper_leaves_no_residue() {
    let src = format!(
        "{NAT}data El (a : ℕ) : Type 0 where
  el : El a

abbrev out : {{a : ℕ}} → El a → ℕ
out el = zero

data A : Type 0 where
  amk : (n : ℕ) → (m : El n) → (k : El (out m)) → ℕ → A

data Q : A → Type 0 where
  q : (n : ℕ) → (m : El n) → (k : El (out m)) → (j : ℕ) → Q (amk n m k j)

abbrev un : (n : ℕ) → (m : El n) → (k : El (out m)) → (j : ℕ) → Q (amk n m k j) → El (out m)
un n m k j (q n' m' k' j') = {{! k' !}}
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for h in ["A.tail_amk_0", "A.tail_amk_1"] {
            assert!(c.ty(h).is_some(), "{h} not derived");
        }
        let d = c.decls.iter().find(|d| d.name == "un").expect("un");
        assert!(d.errors.is_empty(), "{:?}", d.errors);
        assert_eq!(d.goals.len(), 1, "{:?}", d.goals);
        let (ctx, goal) = (d.goals[0].context_text(), d.goals[0].goal_text());
        assert!(
            !ctx.contains("tail_amk") && !goal.contains("tail_amk"),
            "a tail helper's projection at refl was left in the hole report:\n{ctx}\n⊢ {goal}"
        );
        assert!(!ctx.contains("Prim.tr"), "{ctx}");
    });
}

#[test]
fn a_clause_under_an_index_equation_that_is_not_solved_is_refused() {
    // an equation nothing simplifies (a stuck `n + zero` against zero: neither side a variable the case may
    // instantiate, no K): the clause cannot be stated as an equation over its pattern variables (matches §12), whether or
    // not its body is written to take the equations; nor can a case of an `elim` expression be checked there; what to write
    // is the match at a variable index, in a helper that takes the equation (fixtures/…/StuckIndexEquation.antt and its twins)
    let pre = format!(
        "{NAT}infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data IsZ : ℕ → Type 0 where
  isz : IsZ zero

"
    );
    for body in ["suc n", "λ e₁ e₂. suc n"] {
        let src = format!("{pre}abbrev k : (n : ℕ) → IsZ (n + zero) → ℕ\nk n isz = {body}\n");
        let (kind, msg) = first_error(&src, "k");
        assert_eq!(kind, "IndexEquationNotSolved", "{msg}");
        assert!(
            msg.starts_with("cannot solve the index equation `0` = `n + 0`"),
            "{msg}"
        );
    }
    let src = format!(
        "{pre}abbrev k : (n : ℕ) → IsZ (n + zero) → ℕ\nk n z = elim z [ isz ↦ λ e₁ e₂. suc n ]\n"
    );
    let (kind, msg) = first_error(&src, "k");
    assert_eq!(kind, "IndexEquationNotSolved", "{msg}");
    assert!(
        msg.contains("all that is in scope at an `elim` expression is bound outside the match"),
        "{msg}"
    );
    let src = format!(
        "{pre}abbrev at : (n j : ℕ) → IsZ j → Id ℕ j (n + zero) → ℕ\nat n j isz e = suc n\nabbrev k : (n : ℕ) → IsZ (n + zero) → ℕ\nk n z = at n (n + zero) z refl\n\nabbrev k1 : ℕ\nk1 = k zero isz\n"
    );
    assert_eq!(nf(&src, "k1"), "suc zero");
    // an `elim [ … ]` that stands for the function's next argument: refused alike
    let src = format!(
        "{pre}abbrev k : (n : ℕ) → IsZ (n + zero) → ℕ\nk n = elim [ isz ↦ λ e₁ e₂. suc n ]\n"
    );
    let (kind, msg) = first_error(&src, "k");
    assert_eq!(kind, "IndexEquationNotSolved", "{msg}");
    assert!(
        msg.contains("all that is in scope at an `elim` expression is bound outside the match"),
        "{msg}"
    );
    // the other stuck shape: a higher inductive (or indexed) index type has no NoConfusion. A variable against a
    // term containing it under the type's own constructors — `C n n` against `cc : C m (suc m)` — is not stuck but
    // impossible (matches §7.8's cycle step): `g` below takes NO clause for it, and a clause written there is unreachable.
    let src = format!(
        "{NAT}
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data P : S¹ → Type 0 where
  pb : P base
abbrev f : P base → ℕ
f pb = zero

data C : ℕ → ℕ → Type 0 where
  cc : {{m : ℕ}} → C m (suc m)
abbrev g : (n : ℕ) → C n n → ℕ
g n c = elim c [ ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let said = refusal_at_an_index_equation(&c, "f");
    assert!(said.contains("a type with path constructors"), "{said}");
    let g = c.decls.iter().find(|d| d.name == "g").expect("g");
    assert!(g.errors.is_empty(), "{:?}", g.errors);
    let (kind, msg) = first_error(
        &format!(
            "{NAT}
data C : ℕ → ℕ → Type 0 where
  cc : {{m : ℕ}} → C m (suc m)
abbrev g : (n : ℕ) → C n n → ℕ
g n cc = n
"
        ),
        "g",
    );
    assert_eq!(kind, "UnreachableClause", "{msg}");
    assert!(
        msg.contains("is ruled out by the index equation `suc n` = `n`"),
        "{msg}"
    );
}

#[test]
fn an_implicit_that_a_recursive_call_leaves_open_is_told_by_the_functions_name() {
    // the recursive call leaves `{Q}` out, and nothing in it determines it (were it `{P}`, the first argument's check would wait
    // for `xs`, which decides that: spec §4.5)
    let src = format!(
        "{NAT}data L (P : Type 0) : Type 0 where\n  nil : L P\n  cons : P → L P → L P\nabbrev f : {{Q P : Type 0}} → L Q → L P → ℕ\nf x nil = zero\nf x (cons a xs) = f (elim zero [ zero ↦ nil | suc k ↦ nil ]) xs\n"
    );
    assert_eq!(left_open(&src, "f"), ["f {Q = ▢}"]);
}

#[test]
fn a_where_bound_functions_error_is_reported_while_a_hole_stands_in_an_earlier_case() {
    // The compiler takes the hole of `f base` as a constant at a LEVEL of its own context while it works beneath it. The block of the
    // second clause is elaborated in another context, where that level is `x0`: read as the hole there, `go`'s type error passed.
    let src = "\
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Bool : Type 0 where
  true false : Bool
data Eq (x : Bool) : Bool → Type 0 where
  rfl : Eq x x
abbrev f : S¹ → S¹
f base = {! !}
f (loop i) = loop i
  where
    go : (x0 y : Bool) → Eq x0 y
    go x0 y = rfl
";
    let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let e = d.errors.first().expect("refused");
    assert_eq!(e.kind.name(), "TypeMismatch", "{}", e.message.finding());
}

#[test]
fn a_where_bound_functions_body_is_determined_where_it_stands() {
    // the blank in `go` is settled by nothing in the block: only by the use in the clause's right-hand side, which is read afterward
    let src = format!(
        "{NAT}data P : Type 0 where\n  mk : ℕ → ℕ → P\n\ndata Eq (x : P) : P → Type 0 where\n  rfl : Eq x x\n\nabbrev f : ℕ → ℕ → ℕ\nf zero b = b\nf (suc a) b = let e : Eq go (mk a b) = rfl in a\n  where\n    go : P\n    go = mk _ b\n"
    );
    let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let e = d.errors.first().expect("refused");
    assert_eq!(e.kind.name(), "CannotInfer", "{}", e.message.finding());
    assert!(
        e.message.finding().contains(
            "is not determined by the `where` block itself. `go` is made a definition of its own"
        ),
        "{}",
        e.message.finding()
    );
}

#[test]
fn index_equations_for_elim_expressions() {
    // an `elim` EXPRESSION on a scrutinee whose indices are not distinct variables is a rule-3
    // node like a clause split (matches §7.4, §6.5 ¶"A user-written elim"): it re-binds the
    // scrutinee alone, the constructor's fields are solved toward the context, impossible cases
    // are dismissed by conflict — on a named variable, as a genuine `elim [ … ]` chain (where a
    // recursive call still goes through the chain's rule-2 node above and `elim [ ]` at `Fin
    // zero` needs no case), and on a compound scrutinee (let-bound; the goal cannot mention it)
    let fin = "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n";
    let v3 = "abbrev v3 : Vec ℕ (suc (suc (suc zero)))\nv3 = cons {n = suc (suc zero)} (suc zero) (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil))\n";
    let src = format!(
        "{NAT}{VEC}{fin}{v3}
abbrev isNil : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Bool
isNil v = elim v [ cons _ _ ↦ false ]

abbrev vtail : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Vec A n
vtail v = elim v [ cons x xs ↦ xs ]

abbrev vhead : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
vhead = elim [ cons x xs ↦ x ]

abbrev third : ℕ
third = vhead {{A = ℕ}} {{n = zero}} (vtail {{A = ℕ}} {{n = suc zero}} (vtail {{A = ℕ}} {{n = suc (suc zero)}} v3))

abbrev lookup : {{A : Type 0}} {{n : ℕ}} → Vec A n → Fin n → A
lookup = elim [ nil ↦ elim [ ] | cons x (xs → h) ↦ elim [ fz ↦ x | fs i ↦ h i ] ]

abbrev picked : ℕ
picked = lookup {{A = ℕ}} {{n = suc (suc (suc zero))}} v3 (fs {{n = suc (suc zero)}} (fs {{n = suc zero}} (fz {{n = zero}})))

abbrev rep : {{A : Type 0}} → (n : ℕ) → A → Vec A n
rep zero a = nil
rep {{A}} (suc n) a = cons {{n = n}} a (rep {{A = A}} n a)

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

abbrev hd2 : ℕ → ℕ
hd2 a = elim (rep {{A = ℕ}} (suc (suc zero)) a) [ cons x xs ↦ x + a ]

abbrev six : ℕ
six = hd2 (suc (suc (suc zero)))

abbrev b : Bool
b = isNil {{A = ℕ}} {{n = suc (suc zero)}} v3
"
    );
    assert_eq!(nf(&src, "third"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "picked"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "six"), "suc (suc (suc (suc (suc (suc zero)))))");
    assert_eq!(nf(&src, "b"), "false");
    // the scrutinee equation refines a goal that mentions the (named) scrutinee; a nested pattern
    // below the rule-3 root is again a rule-3 split (its index is the solved `suc n`)
    let src = format!(
        "{NAT}{VEC}{v3}
data W : (n : ℕ) → Vec ℕ n → Type 0 where
  w : {{m : ℕ}} → (x : ℕ) → (xs : Vec ℕ m) → W (suc m) (cons {{n = m}} x xs)

abbrev toW : {{n : ℕ}} → (v : Vec ℕ (suc n)) → W (suc n) v
toW = elim [ cons {{n = m}} x xs ↦ w {{m = m}} x xs ]

abbrev second : {{A : Type 0}} {{n : ℕ}} → Vec A (suc (suc n)) → A
second v = elim v [ cons x (cons y ys) ↦ y ]

abbrev two : ℕ
two = second {{A = ℕ}} {{n = suc zero}} v3
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    // a case written for a constructor the equations refute is an impossible case, as in a clause
    let src = format!(
        "{NAT}{VEC}\nabbrev isNil : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Bool\nisNil v = elim v [ nil ↦ true | cons _ _ ↦ false ]\n"
    );
    let (kind, msg) = first_error(&src, "isNil");
    assert_eq!(kind, "UnreachableClause", "{msg}");
    assert!(msg.contains("can never apply"), "{msg}");
    // and a missing case lists only the constructors the equations leave possible
    let src = format!(
        "{NAT}{VEC}\nabbrev bad : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → Bool\nbad v = elim v [ ]\n"
    );
    let (kind, msg) = first_error(&src, "bad");
    assert_eq!(kind, "MissingCases", "{msg}");
    assert!(
        msg.contains("(cons _ _) = …") && !msg.contains("nil"),
        "{msg}"
    );
    // `elim e [ ]` on a named variable at indices every constructor conflicts with is complete,
    // and a case whose FIELD is at such indices says so, by an `elim` with no case (`qa i b`)
    let src = format!(
        "{NAT}{fin}abbrev noFin : {{A : Type 0}} → Fin zero → A
noFin i = elim i [ ]
abbrev noFin2 : {{A : Type 0}} → Fin zero → A
noFin2 = elim [ ]
data Q : Type 0 where
  qa : Fin zero → Bool → Q
  qb : Q
abbrev q0 : Q → ℕ
q0 q = elim q [ qa i b ↦ elim i [ ] | qb ↦ suc zero ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
}

#[test]
fn a_local_elim_binds_nothing_of_the_context_again() {
    // a LOCAL `elim e as P [ … ]` at indices that are variables of the context: a sibling field of the enclosing
    // pattern (xs : Vec A m under `cons x xs`), a binder of the body. Nothing in the context is bound again. (With no motive
    // it is refused: nothing that is bound outside the form is solved. `antt:elim_known_limit_words` holds that.)
    let src = format!(
        "{NAT}{VEC}
abbrev f : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
f nil = zero
f (cons x xs) = elim xs as (λ _ _. ℕ) [ nil ↦ suc zero | cons y (ys → h) ↦ suc (suc h) ]

abbrev five : ℕ
five = f {{A = ℕ}} {{n = suc (suc (suc zero))}} (cons {{n = suc (suc zero)}} zero (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)))

abbrev g : {{A : Type 0}} → ((k : ℕ) → Vec A k → Bool)
g = λ k u. elim u as (λ _ _. Bool) [ nil ↦ true | cons _ _ ↦ false ]

abbrev gb : Bool
gb = g {{A = ℕ}} zero nil
"
    );
    assert_eq!(nf(&src, "five"), "suc (suc (suc (suc (suc zero))))");
    assert_eq!(nf(&src, "gb"), "true");
    // with no motive the variables that the indices MENTION stay fixed: an equation against one is stuck, and the case is
    // refused (matches §12), whatever its body
    let src = format!(
        "{NAT}infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
data IsZ : ℕ → Type 0 where
  isz : IsZ zero

abbrev g2 : (k : ℕ) → IsZ (k + zero) → ℕ
g2 = λ k p. elim p [ isz ↦ λ e₁ e₂. k ]

abbrev g3 : (k : ℕ) → IsZ (k + zero) → ℕ
g3 = λ k p. elim p [ isz ↦ k ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let decl = |n: &str| c.decls.iter().find(|d| d.name == n).expect(n);
    for n in ["g2", "g3"] {
        let e = &decl(n).errors[0];
        assert_eq!(
            e.kind.name(),
            "IndexEquationNotSolved",
            "{n}: {}",
            e.message.finding()
        );
        assert!(
            e.words().contains("write a function by clauses"),
            "{n}: {}",
            e.words()
        );
    }
    // a genuine chain keeps the function's earlier arguments fixed where the clause form re-binds
    // them (the one asymmetry left): its equations stay, so it is refused, and the refusal says the clauses would solve them
    let src = format!(
        "{NAT}
data D : ℕ → Type 0 where
  d0 : D (suc zero)
  ds : {{m : ℕ}} → D (suc m) → D (suc (suc m))
abbrev depth : (n : ℕ) → D (suc n) → ℕ
depth n = elim [ d0 ↦ λ e₁ e₂. zero | ds {{m}} x ↦ λ e₁ e₂. zero ]
abbrev depthC : (n : ℕ) → D (suc n) → ℕ
depthC n d0 = zero
depthC n (ds {{m}} x) = suc (depthC m x)
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let depth = c.decls.iter().find(|d| d.name == "depth").expect("depth");
    let said = depth.errors[0].words();
    assert!(said.contains("write a function by clauses"), "{said}");
    let d = c.decls.iter().find(|d| d.name == "depthC").expect("depthC");
    assert!(d.errors.is_empty() && d.notes.is_empty(), "{d:?}");
    // K is not derivable: `Id A a a` repeats the parameter, the equation `Id A a a` between fixed
    // terms is deletion, and antt has no K — the case stands under it and is refused (J, at a variable
    // index, is rule 2 and fine: `elim_as_motive…` above)
    let src = format!(
        "{NAT}\ndata Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\nabbrev K : (A : Type 0) → (a : A) → (P : Id A a a → Type 0) → P refl → (p : Id A a a) → P p\nK A a P d p = elim p [ refl ↦ d ]\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let k = c.decls.iter().find(|d| d.name == "K").expect("K");
    assert_eq!(
        k.errors[0].kind.name(),
        "IndexEquationNotSolved",
        "{:?}",
        k.errors
    );
    let note = &k.errors[0].message.finding();
    assert!(note.contains("that would be axiom K"), "{note}");
}

/// Index equations whose solution would bind again an argument at a pretype, which cannot be: refused; beside them, texts of the same shapes that are admitted.
#[test]
fn equations_that_would_bind_an_argument_at_a_pretype_again_are_refused() {
    let src = "\
data Bool : Type 0 where
  true false : Bool
data Unit : Type 0 where
  tt : Unit
data W : Bool → Type 0 where
  mk : W true
abbrev f : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W b) → Unit
f i b u mk = tt
abbrev g : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W b) → Unit
g i b u mk = λ e₁ e₂. tt
data Q : Bool → Type 0 where
  qt : Q true
abbrev h : (b : Bool) (x : W b) (i : 𝕀) (u : [ i = 0 ] → Q b) → Unit
h b mk i u = λ e₁ e₂. tt
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in ["f", "g", "h"] {
        refusal_at_an_index_equation(&c, n);
    }
    let src = "\
data Bool : Type 0 where
  true false : Bool
data Unit : Type 0 where
  tt : Unit
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data W2 : Bool → Bool → Type 0 where
  mk2 : (c : Bool) → W2 c true
abbrev k : (i : 𝕀) (b : Bool) (b' : Bool) (u : Bool [ i = 0 ↦ b ]) (u' : Bool [ i = 0 ↦ b' ]) (w : W2 b b') → Unit
k i b b' u u' (mk2 c) = λ e₁ e₂. tt
data Vv : ℕ → Type 0 where
  vz : Vv (suc zero)
abbrev t7 : (n : ℕ) (i : 𝕀) (u : ℕ [ i = 0 ↦ n ]) (w : Vv (suc n)) → Unit
t7 n i u vz = λ e₁ e₂. tt
data W : Bool → Type 0 where
  mk : W true
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev a2 : (b : Bool) (u : Bool) (p : Path Bool u b) (w : W b) → Unit
a2 b u p mk = tt
abbrev ec : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W b) → Unit
ec i b u = elim [ mk ↦ λ e₁ e₂. tt ]
data W3 (p : Bool) : Bool → Bool → Type 0 where
  mk3 : (c : Bool) → W3 p c true
abbrev f3 : (i : 𝕀) (p : Bool) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W3 p b p) → Unit
f3 i p b u (mk3 c) = tt
mod _ (pm : Bool) where
  abbrev f3m : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W3 pm b pm) → Unit
  f3m i b u (mk3 c) = λ e₁ e₂. tt
abbrev rg : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (w : W b) (q : W b [ i = 0 ↦ w ]) → Unit
rg i b u mk q = λ e₁ e₂. tt
data D : Bool → Type 0 where
  d : (c : Bool) → W c → D c
abbrev en2 : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (x : D b) → Unit
en2 i b u x = elim x [ d c mk ↦ tt ]
abbrev en3 : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) → D b → Unit
en3 i b u = elim [ d c mk ↦ tt ]
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in ["k", "t7", "ec", "f3m", "rg", "en3"] {
        refusal_at_an_index_equation(&c, n);
    }
    // (a listed loss)
    for n in ["f3", "en2"] {
        refusal_at_an_index_equation(&c, n);
    }
    for n in ["Path", "a2"] {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// An `hcom`'s tube refusal prints the same two values as a boundary refusal, a hypothesis as the call.
#[test]
fn a_tube_refusal_shows_a_hypothesis_as_the_call() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev h3 : ℕ → ℕ → (i : 𝕀) → ℕ [ ]
h3 zero m = λ i. zero
h3 (suc n) m = λ i. let p : (ℕ → ℕ) → ℕ = λ k. h3 n (k m) i in hcom 0 1 zero [ i = 0 ↦ _. p (λ z. z) | i = 1 ↦ _. zero ]
abbrev plain : ℕ → (i : 𝕀) → ℕ [ ]
plain zero = λ i. zero
plain (suc n) = λ i. hcom 0 1 zero [ i = 0 ↦ _. plain n i | i = 1 ↦ _. zero ]
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let said = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let e = (d.errors.iter())
            .find(|e| e.kind.name() == "BoundaryMismatch")
            .unwrap_or_else(|| panic!("{:?}", d.errors));
        e.message.finding()
    };
    assert!(
        said("h3").starts_with(
            "where `i = 0` this tube starts with `h3 n m 0` (at `0`), but the cap is `0` there — an `hcom`'s tubes must start at the cap"
        ),
        "{}",
        said("h3")
    );
    assert!(
        said("plain").starts_with(
            "where `i = 0` this tube starts with `plain n 0` (at `0`), but the cap is `0` there — an `hcom`'s tubes must start at the cap"
        ),
        "{}",
        said("plain")
    );
}

/// A boundary refusal inside a case's body shows an induction hypothesis as the call, also where no text writes that call.
#[test]
fn a_boundary_refusal_in_a_body_shows_a_hypothesis_as_the_call() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
data W : Type 0 where
  tip : W
  sup : (ℕ → W) → W
abbrev r : W → ℕ → ℕ
r tip m = zero
r (sup n) m = let p : (ℕ → ℕ) → ℕ = λ k. r (n (k m)) m in let pth : Path ℕ zero zero = λ i. p (λ z. z) in zero
abbrev plain : ℕ → ℕ
plain zero = zero
plain (suc n) = let pth : Path ℕ zero zero = λ i. plain n in zero
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let said = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let e = (d.errors.iter())
            .find(|e| e.kind.name() == "BoundaryMismatch")
            .unwrap_or_else(|| panic!("{:?}", d.errors));
        e.message.finding()
    };
    assert_eq!(
        said("r"),
        "on the face `i = 0` this λ's body is `r (n m) m`, but the extension (path) type requires `0` there"
    );
    assert_eq!(
        said("plain"),
        "on the face `i = 0` this λ's body is `plain n`, but the extension (path) type requires `0` there"
    );
}

/// A path constructor's case that disagrees with a face: the error keeps the places that its "here `?1` is …" legend names (`related`).
#[test]
fn a_face_refusal_keeps_the_places_that_its_legend_names() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev const' : {A B : Type 0} → A → B → A
const' a b = a
abbrev f : S¹ → ℕ
f base = zero
f (loop i) = const' (suc zero) _
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let e = d
        .errors
        .iter()
        .find(|e| e.kind.name() == "BoundaryMismatch")
        .unwrap_or_else(|| panic!("{:?}", d.errors));
    assert!(
        e.message
            .finding()
            .contains("here `?0` is the implicit argument {B} of `const'`")
            && (e.message.finding()).contains("`?1` is the `_` written at 11:32"),
        "{}",
        e.message.finding()
    );
    assert_eq!(e.related.len(), 2, "{:?}", e.related);
    // (`loop` has no face that is a recursive field: nothing is said of a recursive call)
    assert!(
        (e.message.finding()).contains("must agree there with the clauses for its end points")
            && !e.message.finding().contains("recursive call"),
        "{}",
        e.message.finding()
    );
}

/// Stuck index equations of several shapes (a bare variable, a constructor over one, a stuck call), in a body, under a shadowing name, nested: refused; their neighbors that can be
/// solved: admitted.
#[test]
fn stuck_equations_of_several_shapes_are_refused() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Unit : Type 0 where
  tt : Unit
data Eq' (a : ℕ) : ℕ → Type 0 where
  rfl' : Eq' a a
data Eq2 (a : ℕ) : ℕ → Type 0 where
  rfl2 : Eq2 a (suc a)
data Vec' : ℕ → Type 0 where
  nil' : Vec' zero
  cons' : (n : ℕ) → ℕ → Vec' n → Vec' (suc n)
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
mod _ (x : ℕ) where
  abbrev sucSide : (y : ℕ) → Eq2 x (suc (suc y)) → Unit
  sucSide y rfl2 = λ e₁ e₂. tt
  abbrev ren : (y : ℕ) → Eq2 x (suc (suc y)) → Unit
  ren n rfl2 = λ e₁ e₂. tt
  abbrev shadow : (y : ℕ) (x : ℕ) → Eq2 x (suc (suc y)) → Unit
  shadow y x rfl2 = tt
  abbrev shadowKept : (y : ℕ) (x : ℕ) (i : 𝕀) (u : ℕ [ i = 0 ↦ x ]) → Eq2 x (suc (suc y)) → Unit
  shadowKept y x i u rfl2 = λ e₁ e₂. tt
abbrev headPlus : (n m : ℕ) → Vec' (n + m) → Unit
headPlus n m nil' = λ e₁ e₂. tt
headPlus n m (cons' k a v) = λ e₁ e₂. tt
abbrev same : (y : ℕ) → (p : Eq' y y) → Id (Eq' y y) p rfl'
same y rfl' = refl
abbrev inBody : (x k : ℕ) → Eq2 x (suc (suc k)) → Unit
inBody = λ x k p. elim p [ rfl2 ↦ λ e₁ e₂. tt ]
data P : Type 0 where
  pr : ℕ → ℕ → P
data F : P → Type 0 where
  mkF : (a b : ℕ) → F (pr (suc a) b)
mod _ (p : P) where
  abbrev nestA : F p → Unit
  nestA (mkF (suc a) d) = λ e₁ e₂. tt
  nestA (mkF zero d) = λ e₁ e₂. tt
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in [
        "sucSide",
        "ren",
        "shadowKept",
        "headPlus",
        "same",
        "inBody",
        "nestA",
    ] {
        refusal_at_an_index_equation(&c, n);
    }
    for n in ["◌+◌", "shadow"] {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// … and where a face's wanted value holds a recursive field's hypothesis, here an infinitary field applied, `f zero`, the refusal shows the call.
#[test]
fn a_face_refusal_shows_the_hypothesis_of_an_infinitary_field_as_the_call() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data W : Type 0 where
  leaf : W
  sup : (ℕ → W) → W
  ip : (f : ℕ → W) (i : 𝕀) → W [ i = 0 ↦ sup f | i = 1 ↦ f zero ]
abbrev g : W → ℕ
g leaf = zero
g (sup f) = suc zero
g (ip f i) = suc zero
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "g").expect("g");
    let e = d
        .errors
        .iter()
        .find(|e| e.kind.name() == "BoundaryMismatch")
        .unwrap_or_else(|| panic!("{:?}", d.errors));
    assert!(
        e.message.finding().contains(
            "on the face `i = 1` the case `g (ip f i)` gives `1`, where `g (f 0)` is wanted"
        ),
        "{}",
        e.message.finding()
    );
}

/// A `mutual` block written hole-first keeps its goals: a sibling's case not yet produced is a
/// metavariable made at the block's base only where its type is CLOSED there — an unfinished earlier
/// case of the waiting member's (a hole under a constructor), named by a path constructor's face,
/// stands in that type over the member's own context, and the metavariable is then made there as before.
#[test]
fn a_mutual_block_with_an_unfinished_case_under_a_siblings_face_keeps_its_goals() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
mutual
  data NodeH : Type 0 where
    lf : ℕ → NodeH
  data ChainH : Type 0 where
    cc : NodeH → ChainH
    lk : (k : ℕ) (i : 𝕀) → ChainH [ i = 0 ↦ cc (lf k) | i = 1 ↦ cc (lf k) ]
abbrev mutual
  fa : NodeH → ℕ → ℕ
  fa (lf k) n = suc {! !}
  fb : ChainH → ℕ → ℕ
  fb (cc x) n = fa x n
  fb (lk k i) n = {! !}
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let decl = |n: &str| c.decls.iter().find(|d| d.name == n).expect(n);
    for n in ["fa", "fb"] {
        assert!(
            decl(n).errors.iter().all(|e| e.kind.name() != "Internal"),
            "{n}: {:?}",
            decl(n).errors
        );
    }
    assert_eq!(
        decl("fa").goals.len() + decl("fb").goals.len(),
        2,
        "{:?}",
        c.decls
    );
}

/// A block of functions in which a member's case plainly mentions an argument of that member alone: `{X}` of `idT` is solved by `A`'s written type, `K n`. The finished block is
/// admitted. A sketch of it stands and keeps its goal, and is told of no dead end.
#[test]
fn a_members_case_may_mention_an_argument_of_that_member_alone() {
    let src = |node: &str| {
        format!(
            "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev K : ℕ → Type 1
K n = Type 0
abbrev idT : {{X : Type 1}} → X → X
idT x = x
abbrev cstT : {{Y : Type 1}} → Y → ℕ → ℕ
cstT y n = n
mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil : Forest A
    fcons : Tree A → Forest A → Forest A
abbrev mutual
  sizeT : (n : ℕ) → (A : K n) → Tree A → ℕ
  sizeT n A (node a f) = {node}
  sizeF : (n : ℕ) → (A : K n) → Forest A → ℕ
  sizeF n A fnil = cstT (idT A) zero
  sizeF n A (fcons t f) = sizeT n A t
"
        )
    };
    let check = |s: String| crate::session::check_file(&s, antt_terms::StackBudget::UNLIMITED);
    let finished = check(src("suc (sizeF n A f)"));
    assert!(finished.accepted(), "{:?}", finished.decls);
    let sketch = check(src("?"));
    let decl = |n: &str| sketch.decls.iter().find(|d| d.name == n).expect("declared");
    assert_eq!(decl("sizeT").goals.len(), 1, "{:?}", sketch.decls);
    for n in ["sizeT", "sizeF"] {
        assert!(decl(n).errors.is_empty(), "{n}: {:?}", decl(n).errors);
    }
}

/// A chain of solutions in a member of a `mutual` block, the first or the second, makes no auxiliary definition; a compiled case is listed with its member.
#[test]
fn a_compiled_case_of_a_mutual_block_is_listed_with_its_member() {
    let chain = "let x0 = tt in let x1 = dup x0 in let x2 = dup x1 in let x3 = dup x2 in let x4 = dup x3 in let x5 = dup x4 in let x6 = dup x5 in let x7 = dup x6 in let x8 = dup x7 in stop x8\n    where\n      stop : {X : Type 8} → X → Unit\n      stop x = tt";
    for (first, second) in [(chain, "tt"), ("tt", chain)] {
        let src = format!(
            "\
data Unit : Type 0 where
  tt : Unit
abbrev Pair {{ℓ}} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P
abbrev dup {{ℓ}} : {{A : Type ℓ}} → A → Pair A A
dup a = λ P p. p a a
mutual
  data A : Type 0 where
    a0 : A
    a1 : B → A
  data B : Type 0 where
    b0 : B
    b1 : A → B
abbrev mutual
  fa : A → Unit
  fa a0 = {first}
  fa (a1 b) = fb b
  fb : B → Unit
  fb b0 = {second}
  fb (b1 a) = fa a
"
        );
        let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let decl = |n: &str| c.decls.iter().find(|d| d.name == n).expect("declared");
        for n in ["fa", "fb"] {
            assert!(decl(n).errors.is_empty(), "{n}: {:?}", decl(n).errors);
        }
        for n in ["fa", "fb"] {
            for case in &decl(n).auxiliary {
                assert!(
                    case.what.starts_with("a part of what") || case.name.ends_with(".stop"),
                    "{n}: {case:?}"
                );
                assert!(case.name.split('.').any(|part| part == n), "{n}: {case:?}");
            }
        }
    }
}

/// What the members of a block share is made between the members, and is named after the first. So too under a header whose reading goes in and out of arenas on the way (a partial element's type does): the block's auxiliaries are
/// listed and named as they are with no header. (The text is the fixture ACaseHeldBackForALaterMembersCase's.)
#[test]
fn a_blocks_auxiliaries_are_named_alike_under_a_header_that_is_read_through_arenas() {
    const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev K : ℕ → Type 1
K n = Type 0

abbrev cst : {X : Type 0} → X → ℕ → ℕ
cst x y = y

mutual
  data NodeH (A : Type 0) : Type 0 where
    lf : A → NodeH A
  data ChainH (A : Type 0) : Type 0 where
    cc : NodeH A → ChainH A
    lk : (k : A) (i : 𝕀) → ChainH A [ i = 0 ↦ cc (lf k) | i = 1 ↦ cc (lf k) ]

";
    const BLOCK: [&str; 6] = [
        "abbrev mutual",
        "  fb : (m : ℕ) → (A : K m) → ChainH A → ℕ → ℕ",
        "  fb m A (cc x) y = fa m A x y",
        "  fb m A (lk k i) y = cst k (add y y)",
        "  fa : (m : ℕ) → (A : K m) → NodeH A → ℕ → ℕ",
        "  fa m A (lf k) y = cst k (add y y)",
    ];
    // for each member: what each of its auxiliaries is said to be, and after which member it is named
    let listed = |src: String| -> Vec<(String, String, Vec<&'static str>)> {
        let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let mut all = Vec::new();
        for n in ["fb", "fa"] {
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
            for a in &d.auxiliary {
                let after = ["fb", "fa"]
                    .into_iter()
                    .filter(|m| a.name.split('.').any(|part| part == *m));
                all.push((n.to_string(), a.what.to_string(), after.collect()));
            }
        }
        all
    };
    let plain = listed(format!("{HEAD}{}\n", BLOCK.join("\n")));
    let indented: Vec<String> = BLOCK.iter().map(|line| format!("  {line}")).collect();
    let under = listed(format!(
        "{HEAD}mod _ (j : 𝕀) (h : [ j = 0 ] → ℕ) where\n{}\n",
        indented.join("\n")
    ));
    // (That the header's reading leaves no arena in hand is held by a check of the block's task itself, in a build for tests, where the shared
    // definitions are made. This text has one such definition.)
    assert!(!plain.is_empty());
    assert_eq!(under, plain);
}

/// A chain of implicit solutions inside a member of a `mutual` block —
/// Kovács's `pairTest` shape, each `dup`'s `{A}` the pair type before it — is not written out at its
/// full size into the member's term. The member's `where` helper is a definition.
#[test]
fn a_chain_of_implicit_solutions_in_a_mutual_member_is_shared_not_inlined() {
    let src = "\
data Unit : Type 0 where
  tt : Unit
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a
mutual
  data A : Type 0 where
    a0 : A
    a1 : B → A
  data B : Type 0 where
    b0 : B
    b1 : A → B
abbrev mutual
  fa : A → Unit
  fa a0 = let x0 = tt in let x1 = dup x0 in let x2 = dup x1 in let x3 = dup x2 in let x4 = dup x3 in let x5 = dup x4 in let x6 = dup x5 in let x7 = dup x6 in let x8 = dup x7 in let x9 = dup x8 in let x10 = dup x9 in let x11 = dup x10 in let x12 = dup x11 in stop x12
    where
      stop : {X : Type 12} → X → Unit
      stop x = tt
  fa (a1 b) = fb b
  fb : B → Unit
  fb b0 = tt
  fb (b1 a) = fa a
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let decl = |n: &str| c.decls.iter().find(|d| d.name == n).expect(n);
    for n in ["fa", "fb"] {
        assert!(decl(n).errors.is_empty(), "{n}: {:?}", decl(n).errors);
    }
    let aux = &decl("fa").auxiliary;
    assert!(
        aux.iter().any(|a| a.name.ends_with("fa.@where.stop")),
        "{aux:?}"
    );
    // (whether the block's compiled cases are made definitions depends on the form that its members' terms take)
    let of_fb = &decl("fb").auxiliary;
    assert!(
        (of_fb.iter()).all(|a| a.what.starts_with("a part of what")),
        "`fb` has no chain and should list no auxiliary definition but its compiled cases; got {of_fb:?}"
    );
    // measured when set: 1,749 kernel steps (233,415 with the chain inlined into the member's term)
    assert!(
        decl("fa").steps.kernel < 20_000,
        "`fa` took {} kernel steps (bound 20,000): the chain of implicit solutions in its first \
         clause is probably written out in the member's term",
        decl("fa").steps.kernel
    );
}

/// Index equations that are stuck on a variable bound outside the match, which came to the constructor's side through a field: by parameters, by an implicit, by a literal, inside a
/// constructor's form. Each is refused. (The words: `tests::matches_words*`.)
#[test]
fn equations_stuck_on_the_constructors_side_are_refused() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Unit : Type 0 where
  tt : Unit
data DP2 (p r : ℕ) : ℕ → ℕ → ℕ → Type 0 where
  cp2 : (z : ℕ) → DP2 p r zero z z
data DS3 : ℕ → ℕ → ℕ → Type 0 where
  cs3 : (y z : ℕ) → DS3 (suc y) (suc z) z
data DJ {B : Type 0} : B → ℕ → ℕ → Type 0 where
  cj : (b : B) (z : ℕ) → DJ b z z
mod _ (q : ℕ) where
  abbrev implOnly : (k : ℕ) → DJ zero q (suc k) → Unit
  implOnly k (cj b z) = tt
  abbrev par2 : (k : ℕ) → DP2 q q zero q (suc k) → Unit
  par2 k (cp2 z) = tt
  abbrev inj3 : (k : ℕ) → DS3 (suc q) (suc q) (suc k) → Unit
  inj3 k (cs3 y z) = tt
  data E3 : ℕ → ℕ → ℕ → Type 0 where
    f3 : (z : ℕ) → E3 z z q
  abbrev lit3f : (j k : ℕ) → E3 q (suc k) j → Unit
  lit3f j k (f3 z) = tt
abbrev par2Adv : (q q' k : ℕ) → DP2 q q zero q' (suc k) → Unit
par2Adv q q' k (cp2 z) = tt
abbrev inj3Second : (q q' k : ℕ) → DS3 (suc q) (suc q') (suc k) → Unit
inj3Second q q' k (cs3 y z) = tt
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in ["implOnly", "par2", "inj3", "lit3f"] {
        refusal_at_an_index_equation(&c, n);
    }
    // (with an argument of its own at that index)
    for n in ["par2Adv", "inj3Second"] {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// So where the outside variable stands on the constructor's side because an earlier equation of the same case solved a field to it.
#[test]
fn equations_against_an_outside_variable_that_came_through_a_field_are_refused() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Unit : Type 0 where
  tt : Unit
data D : ℕ → ℕ → Type 0 where
  c : (z : ℕ) → D z z
mod _ (q : ℕ) where
  abbrev viaField : (k : ℕ) → D q (suc k) → Unit
  viaField k (c z) = tt
  abbrev viaChain : (k : ℕ) → D q (suc k) → Unit
  viaChain k = elim [ c z ↦ tt ]
abbrev viaFieldAdv : (q' k : ℕ) → D q' (suc k) → Unit
viaFieldAdv q' k (c z) = tt
mod _ (x : ℕ) where
  data E : ℕ → ℕ → Type 0 where
    e : (z : ℕ) → E z x
  abbrev literal : (k : ℕ) → E x (suc k) → Unit
  literal k (e z) = tt
  data E4 : ℕ → ℕ → ℕ → ℕ → Type 0 where
    e4 : (a z : ℕ) → E4 a z x z
  abbrev mix : (w k : ℕ) → E4 x w w (suc k) → Unit
  mix w k (e4 a z) = tt
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in ["viaField", "viaChain", "literal", "mix"] {
        refusal_at_an_index_equation(&c, n);
    }
    // (with an argument of its own at that index)
    {
        let n = "viaFieldAdv";
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// A first-half refusal that names other clauses or patterns by number carries their places as
/// data too (s7 §7.2's `related`): `Related::Clause` for a whole clause, `Related::Pattern` for a
/// pattern inside one (`clause_error`).
#[test]
fn a_clause_refusal_keeps_the_places_of_the_clauses_and_patterns_it_names() {
    use crate::elab::error::Related;
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev twice : ℕ → ℕ
twice zero = zero
twice zero = suc zero
twice (suc n) = n
abbrev inexact : ℕ → ℕ → ℕ
inexact zero m = m
inexact (n , k) zero = n
abbrev arity : ℕ → ℕ → ℕ
arity zero = λ m. m
arity (suc n) m = n
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let text = |at: crate::span::Span| &src[at.start as usize..at.end as usize];
    let err = |n: &str| {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        d.errors
            .first()
            .unwrap_or_else(|| panic!("`{n}` should be refused"))
            .clone()
    };
    let overlap = err("twice");
    assert_eq!(overlap.kind.name(), "OverlappingClauses", "{overlap:?}");
    match overlap.related.as_slice() {
        // (the refusal stands at the second clause; the other clause it names is the first)
        [Related::Clause { at }] => assert_eq!(text(*at), "twice zero = zero", "{overlap:?}"),
        other => panic!(
            "`twice`'s refusal should list the other clause as a `Related::Clause`; got {other:?}"
        ),
    }
    let split = err("inexact");
    assert_eq!(split.kind.name(), "NotExactSplit", "{split:?}");
    match split.related.as_slice() {
        // (the constructor pattern that clause 1 writes at the first argument)
        [Related::Pattern { at }] => assert_eq!(text(*at), "zero", "{split:?}"),
        other => panic!(
            "`inexact`'s refusal should list the constructor pattern as a `Related::Pattern`; got {other:?}"
        ),
    }
    let arity = err("arity");
    assert_eq!(arity.kind.name(), "NotExactSplit", "{arity:?}");
    match arity.related.as_slice() {
        // (two clauses of different arity are both parties to the fault: the refusal stands at neither, and both are listed)
        [Related::Clause { at: one }, Related::Clause { at: other }] => assert_eq!(
            (text(*one), text(*other)),
            ("arity zero = λ m. m", "arity (suc n) m = n"),
            "{arity:?}"
        ),
        other => {
            panic!("`arity`'s refusal should list both clauses as `Related::Clause`; got {other:?}")
        }
    }
}

/// A path constructor's case refused at a face that is a recursive field's induction hypothesis shows the call when no pattern named the hypothesis.
#[test]
fn a_boundary_refusal_shows_an_unnamed_hypothesis_as_the_call() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data T : Type 0 where
  leaf : T
  node : T → T
  sq : (t : T) (i : 𝕀) → T [ i = 0 ↦ node t | i = 1 ↦ t ]
abbrev g : T → ℕ
g leaf = zero
g (node t) = g t
g (sq t i) = zero
abbrev adv : T → ℕ
adv = elim [ leaf ↦ zero | node (t → ht) ↦ ht | sq (x → hx) i ↦ zero ]
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "g").expect("g");
    let e = d
        .errors
        .first()
        .expect("`g` should be refused at a face of `sq`");
    assert_eq!(e.kind.name(), "BoundaryMismatch", "{e:?}");
    assert!(
        e.message.finding().contains("where `g t` is wanted"),
        "{}",
        e.message.finding()
    );
    // a hypothesis that a case of an `elim` NAMES is shown by that name
    let d = c.decls.iter().find(|d| d.name == "adv").expect("adv");
    let e = d
        .errors
        .first()
        .expect("`adv` should be refused at a face of `sq`");
    assert!(
        e.message.finding().contains("where `hx` is wanted"),
        "the refusal should show `hx`; got: {}",
        e.message.finding()
    );
}

/// How a boundary refusal shows a hypothesis does not depend on which clause comes first. A hypothesis that an enclosing case of an `elim` chain names is shown by that name.
#[test]
fn a_boundary_refusal_says_what_a_hypothesis_is_whatever_the_order_of_the_clauses() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev pointFirst : ℕ → S1 → ℕ
pointFirst zero s = zero
pointFirst (suc n) base = pointFirst n base
pointFirst (suc n) (loop i) = suc zero
abbrev pointLast : ℕ → S1 → ℕ
pointLast zero s = zero
pointLast (suc n) (loop i) = suc zero
pointLast (suc n) base = pointLast n base
abbrev named : ℕ → S1 → ℕ
named = elim [ zero ↦ λ s. zero | suc (n → hn) ↦ elim [ base ↦ hn base | loop i ↦ suc zero ] ]
data T : Type 0 where
  lf : T
  nd : T → T
  sq : (t : T) (i : 𝕀) → T [ i = 0 ↦ nd t | i = 1 ↦ t ]
abbrev subSecond : T → ℕ → ℕ
subSecond lf m = zero
subSecond (nd t) m = subSecond t m
subSecond (sq x i) zero = subSecond x zero
subSecond (sq x i) (suc m) = suc zero
abbrev tupled : T → ℕ → (ℕ × ℕ) → ℕ
tupled lf m p = zero
tupled (nd t) m p = tupled t m p
tupled (sq x i) zero (a , b) = suc zero
tupled (sq x i) (suc m) (a , b) = suc zero
abbrev tupledSecond : T → ℕ → (ℕ × ℕ) → ℕ
tupledSecond lf m p = zero
tupledSecond (nd t) m p = tupledSecond t m p
tupledSecond (sq x i) zero (a , b) = tupledSecond x zero (a , b)
tupledSecond (sq x i) (suc m) (a , b) = suc zero
data Bool : Type 0 where
  true false : Bool
data G : Bool → Type 0 where
  ga : G true
  gb : G false
  gn : G true → G true
  gp : (x : G true) (i : 𝕀) → G true [ i = 0 ↦ gn x | i = 1 ↦ x ]
abbrev refuted : ℕ → G false → ℕ
refuted zero y = zero
refuted (suc n) gb = refuted n gb
data ⊥ : Type 0 where
data F : Bool → Type 0 where
  fa : F true
  fb : F false
  fp : (i : 𝕀) → F true [ i = 0 ↦ fa | i = 1 ↦ fa ]
abbrev unreached : ℕ → Bool → F true → ⊥ → ℕ
unreached zero c y e = zero
unreached (suc n) true fa e = unreached n true fa e
unreached (suc n) false fa e = unreached n false fa e
abbrev written : ℕ → F true → ℕ
written zero y = zero
written (suc n) fa = written n fa
written (suc n) (fp i) = zero
abbrev blank : ℕ → F true → ℕ
blank = elim [ zero ↦ λ y. zero | suc (n → _) ↦ elim [ fa ↦ blank n fa | fp i ↦ zero ] ]
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    let msg = |n: &str| -> String {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        d.errors
            .first()
            .map(|e| e.message.finding())
            .unwrap_or_default()
    };
    let kind = |n: &str| -> String {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        d.errors.first().map(|e| e.kind.name()).unwrap_or_default()
    };
    for n in ["pointFirst", "pointLast"] {
        let wanted = format!("where `{n} n base` is wanted");
        assert!(msg(n).contains(&wanted), "{}", msg(n));
    }
    // (a later argument is matched after a dimension one of whose faces is a recursive field)
    for n in ["subSecond", "tupled", "tupledSecond"] {
        assert_eq!(kind(n), "BoundaryMismatch", "{n}: {}", msg(n));
    }
    // a case that the index equations refute (`gp` at `G false`) meets its faces; the refusal of a written case shows the enclosing `suc` case's hypothesis as the call
    assert_eq!(msg("refuted"), "");
    assert!(
        msg("written").contains("written n fa"),
        "{}",
        msg("written")
    );
    // (a case that no clause reaches is missing; a bare `elim` makes no call of the function)
    assert_eq!(kind("unreached"), "MissingCases", "{}", msg("unreached"));
    assert_eq!(kind("blank"), "NotStructural", "{}", msg("blank"));
    // an enclosing case of an `elim` chain names it: it is shown by that name
    // (and nothing is called out of scope: the case writes `loop i`)
    assert!(
        msg("named").contains("where `hn base` is wanted")
            && !msg("named").contains("not in scope"),
        "`named`'s refusal should show `hn base`; got: {}",
        msg("named")
    );
}

/// Index equations in a chain of bare `elim`s, each beside the same match by clauses: the chain binds nothing of the function's earlier arguments again, so it is refused where the
/// clauses solve the equation.
#[test]
fn a_chain_of_bare_elims_is_refused_where_clauses_solve_the_equation() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Unit : Type 0 where
  tt : Unit
data Eq' (a : ℕ) : ℕ → Type 0 where
  rfl' : Eq' a a
data D : ℕ → ℕ → Type 0 where
  c : (z : ℕ) → D z z
data P2 : ℕ → ℕ → Type 0 where
  p2 : (n : ℕ) → P2 (suc n) n
data E3 (a : ℕ) : ℕ → ℕ → Type 0 where
  e3 : (n : ℕ) → E3 a n n
mod _ (q : ℕ) where
  abbrev d3 : (k : ℕ) → D k q → Unit
  d3 k = elim [ c z ↦ tt ]
  abbrev d3c : (k : ℕ) → D k q → Unit
  d3c k (c z) = tt
  abbrev d2 : (k : ℕ) → D q k → Unit
  d2 k = elim [ c z ↦ tt ]
  abbrev d1 : (k : ℕ) → D q (suc k) → Unit
  d1 k = elim [ c z ↦ tt ]
mod _ (x : ℕ) where
  abbrev m1 : (y : ℕ) → P2 (suc y) x → Unit
  m1 y = elim [ p2 n ↦ tt ]
  abbrev m1c : (y : ℕ) → P2 (suc y) x → Unit
  m1c y (p2 n) = tt
  abbrev e3a : (y : ℕ) → E3 y x y → Unit
  e3a y = elim [ e3 n ↦ tt ]
  abbrev e3ac : (y : ℕ) → E3 y x y → Unit
  e3ac y (e3 n) = tt
  abbrev c1 : Eq' zero x → Unit
  c1 = elim [ rfl' ↦ tt ]
  abbrev atParam : (y : ℕ) → Eq' y x → Unit
  atParam y rfl' = tt
  abbrev renamed : (y : ℕ) → E3 y x y → Unit
  renamed w (e3 n) = tt
abbrev kept : (p q : ℕ) → Eq' p q → (i : 𝕀) → ℕ [ i = 0 ↦ q ] → Unit
kept p q rfl' i s = tt
abbrev keptParam : (y : ℕ) → (i : 𝕀) → (s : ℕ [ i = 0 ↦ y ]) → (u : ℕ) → Eq' y (suc u) → Unit
keptParam y i s u = elim [ rfl' ↦ λ e₁ e₂. tt ]
abbrev keptParamC : (y : ℕ) → (i : 𝕀) → (s : ℕ [ i = 0 ↦ y ]) → (u : ℕ) → Eq' y (suc u) → Unit
keptParamC y i s u rfl' = λ e₁ e₂. tt
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in [
        "d3",
        "d2",
        "d1",
        "m1",
        "e3a",
        "c1",
        "keptParam",
        "keptParamC",
    ] {
        refusal_at_an_index_equation(&c, n);
    }
    // (a listed loss)
    {
        let n = "kept";
        refusal_at_an_index_equation(&c, n);
    }
    for n in ["d3c", "m1c", "e3ac", "atParam", "renamed"] {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// Index equations against a variable that is bound outside the function (a module's parameter, an enclosing clause's variable), by clauses, in a chain of bare `elim`s and in a local
/// `elim`: refused. The same equations against a variable of the function's own: admitted. (The words: `tests::matches_words*`.)
#[test]
fn equations_against_what_is_bound_outside_the_function_are_refused() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Unit : Type 0 where
  tt : Unit
data Eq' (a : ℕ) : ℕ → Type 0 where
  rfl' : Eq' a a
data Eq2 (a : ℕ) : ℕ → Type 0 where
  rfl2 : Eq2 a (suc a)
data G (a : ℕ) : ℕ → Type 0 where
  g : G a zero
data Z2 : ℕ → ℕ → Type 0 where
  z2 : Z2 zero zero
abbrev outer : (p q : ℕ) → Eq' p q → Unit
outer p q d = go p d where
  go : (p' : ℕ) → Eq' p' q → Unit
  go p' rfl' = tt
abbrev underSuc : (p q : ℕ) → Eq2 p (suc q) → Unit
underSuc p q d = go p d where
  go : (p' : ℕ) → Eq2 p' (suc q) → Unit
  go p' rfl2 = tt
abbrev outerFixed : (q : ℕ) → Unit
outerFixed q = go0 where
  go0 : Eq' zero q → Unit
  go0 rfl' = tt
abbrev underSucFixed : (q : ℕ) → Unit
underSucFixed q = go1 where
  go1 : Eq2 zero (suc q) → Unit
  go1 rfl2 = tt
abbrev own : (p q : ℕ) → Eq' p q → Unit
own p q rfl' = tt
abbrev ownRigid : (y : ℕ) → G y y → Unit
ownRigid y g = tt
mod _ (x : ℕ) where
  abbrev atMod : Eq' zero x → Unit
  atMod rfl' = tt
  abbrev helperFixed : Unit
  helperFixed = go2 where
    go2 : Eq' zero x → Unit
    go2 rfl' = tt
  abbrev solvedFirst2 : (y : ℕ) → Eq' x y → Eq' zero y → Unit
  solvedFirst2 y rfl' rfl' = λ e₁ e₂. tt
  abbrev atParam : (y : ℕ) → Eq' y x → Unit
  atParam y rfl' = tt
  abbrev atOwn : (y : ℕ) → Eq' x y → Unit
  atOwn y rfl' = tt
  abbrev byHand : G x x → Unit
  byHand g = λ e₁ e₂. tt
  abbrev helper : (y : ℕ) → Eq' y x → Unit
  helper y d = go y d where
    go : (y' : ℕ) → Eq' y' x → Unit
    go y' rfl' = tt
abbrev inElim : (q : ℕ) → Z2 q (suc q) → Unit
inElim q d = elim d [ z2 ↦ λ e₁ e₂ e₃. tt ]
mod _ (q : ℕ) where
  abbrev shadowed : (q' : ℕ) → Eq' q q' → Unit
  shadowed q rfl' = go q rfl' where
    go : (r : ℕ) → Eq' r q → Unit
    go r rfl' = tt
mod _ (q : ℕ) where
  abbrev hidden : (q' : ℕ) → Eq' q q' → Unit
  hidden q rfl' = go0 where
    go0 : Eq' zero q → Unit
    go0 rfl' = tt
mod _ (x : ℕ) where
  abbrev solvedFirst : (y z : ℕ) → Eq' x y → Eq' z y → Unit
  solvedFirst y z rfl' rfl' = tt
  abbrev chainAtParam : (y : ℕ) → Eq' y x → Unit
  chainAtParam y = elim [ rfl' ↦ tt ]
  abbrev chainFixed : Eq' zero x → Unit
  chainFixed = elim [ rfl' ↦ tt ]
abbrev outerChain : (p q : ℕ) → Eq' p q → Unit
outerChain p q d = go p d where
  go : (p' : ℕ) → Eq' p' q → Unit
  go p' = elim [ rfl' ↦ tt ]
abbrev chainOwn : (n : ℕ) → Eq2 zero (suc n) → Unit
chainOwn n = elim [ rfl2 ↦ tt ]
abbrev chainInChain : (n : ℕ) → ℕ → Eq2 zero (suc n) → Unit
chainInChain n = elim [ zero ↦ elim [ rfl2 ↦ tt ] | suc k ↦ elim [ rfl2 ↦ tt ] ]
data WrapE (a : ℕ) : Type 0 where
  wrapE : (n : ℕ) → Eq' n a → WrapE a
mod _ (x : ℕ) where
  abbrev chainConSide : (y : ℕ) → Eq' x (suc y) → Unit
  chainConSide y = elim [ rfl' ↦ tt ]
  abbrev chainConOwn : (y : ℕ) → Eq2 x (suc y) → Unit
  chainConOwn y = elim [ rfl2 ↦ tt ]
  abbrev localOutside : Eq2 zero (suc x) → Unit
  localOutside d = elim d [ rfl2 ↦ λ e₁ e₂. tt ]
  abbrev nestedOutside : WrapE x → Unit
  nestedOutside = elim [ wrapE n rfl' ↦ λ e₁ e₂. tt ]
";
    let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
    for n in [
        "outerFixed",
        "underSucFixed",
        "atMod",
        "helperFixed",
        "solvedFirst2",
        "byHand",
        "inElim",
        "hidden",
        "chainAtParam",
        "chainFixed",
        "outerChain",
        "chainOwn",
        "chainInChain",
        "chainConSide",
        "chainConOwn",
        "localOutside",
    ] {
        refusal_at_an_index_equation(&c, n);
    }
    {
        let n = "nestedOutside";
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert_eq!(d.errors[0].kind.name(), "ExpectedFunctionType", "{n}");
    }
    for n in [
        "outer",
        "underSuc",
        "own",
        "ownRigid",
        "atParam",
        "atOwn",
        "helper",
        "shadowed",
        "solvedFirst",
    ] {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {:?}", d.errors);
    }
}

/// A flat `elim` expression is the eliminator, placed directly, and nothing checks it against its text (matches §12,
/// `oracle::place_directly`). What that code is trusted for is pinned here on the honest code, at types where the kernel's typing
/// could not tell a mistake: the right constructor's case, field, hypothesis, field against its own hypothesis, and scrutinee.
#[test]
fn a_flat_elim_is_placed_as_it_is_written() {
    let src = format!(
        "{NAT}
data P : Type 0 where
  mk : Bool → Bool → P
data T : Type 0 where
  leaf : T
  node : T → T → T
abbrev not : Bool → Bool
not true = false
not false = true
abbrev con : Bool → ℕ
con b = elim b [ false ↦ suc zero | true ↦ zero ]
abbrev conT : ℕ
conT = con true
abbrev field : P → Bool
field p = elim p [ mk a b ↦ a ]
abbrev fieldV : Bool
fieldV = field (mk true false)
abbrev hyp : T → ℕ
hyp t = elim t [ leaf ↦ zero | node (a → ha) (b → hb) ↦ suc ha ]
abbrev hypV : ℕ
hypV = hyp (node (node leaf leaf) leaf)
abbrev own : ℕ → ℕ → ℕ
own m n = elim n [ zero ↦ m | suc (k → h) ↦ k ]
abbrev ownV : ℕ
ownV = own (suc (suc (suc zero))) (suc (suc zero))
abbrev scr : Bool → Bool → ℕ
scr a b = elim b [ true ↦ zero | false ↦ suc zero ]
abbrev scrV : ℕ
scrV = scr true false
abbrev cmp : Bool → ℕ
cmp a = elim (not a) [ true ↦ zero | false ↦ suc zero ]
abbrev cmpV : ℕ
cmpV = cmp true
"
    );
    for (name, value) in [
        ("conT", "zero"),
        ("fieldV", "true"),
        ("hypV", "suc (suc zero)"),
        ("ownV", "suc zero"),
        ("scrV", "suc zero"),
        ("cmpV", "suc zero"),
    ] {
        assert_eq!(nf(&src, name), value, "{name}");
    }
}

/// In a case's body a name of the context means the context's entry, whichever way the expression goes (matches §12.4): with a named
/// hypothesis the expression runs at other indices than the one it stands at, and an index variable's name must not follow them.
#[test]
fn a_name_of_the_context_means_the_same_in_a_flat_elim_and_a_compiled_one() {
    let src = format!(
        "{NAT}{VEC}
abbrev flat : (n : ℕ) → Vec ℕ n → ℕ
flat n v = elim v as (λ _ _. ℕ) [ nil ↦ n | cons y (ys → ih) ↦ ih ]
abbrev comp : (n : ℕ) → Vec ℕ n → ℕ
comp n v = elim v as (λ _ _. ℕ) [ nil ↦ n | cons zero (ys → ih) ↦ ih | cons (suc k) (ys → ih) ↦ ih ]
abbrev two : Vec ℕ (suc (suc zero))
two = cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)
abbrev a : ℕ
a = flat (suc (suc zero)) two
abbrev b : ℕ
b = comp (suc (suc zero)) two
"
    );
    assert_eq!(nf(&src, "a"), "suc (suc zero)");
    assert_eq!(nf(&src, "b"), "suc (suc zero)");
}

/// A case's body is elaborated under the enclosing clause's own leaf (matches §12), so a sibling of a `mutual` block can be called in it.
#[test]
fn a_sibling_is_called_inside_a_case_of_an_elim_expression() {
    let src = format!(
        "{NAT}
abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
mutual
  data Tree : Type 0 where
    tn : ℕ → Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest
abbrev mutual
  sizeT : Tree → Bool → ℕ
  sizeT (tn n f) b = elim b [ true ↦ suc (sizeF f) | false ↦ n ]
  sizeF : Forest → ℕ
  sizeF fnil = zero
  sizeF (fcons t r) = add (sizeT t true) (elim r [ fnil ↦ zero | fcons _ _ ↦ sizeF r ])
abbrev three : ℕ
three = sizeT (tn zero (fcons (tn zero fnil) (fcons (tn zero fnil) fnil))) true
"
    );
    assert_eq!(nf(&src, "three"), "suc (suc (suc zero))");
}

/// An empty `elim` is typed at every motive: the kernel's word that the matched type is empty, where the compiler refutes each
/// constructor by its index.
#[test]
fn an_empty_elim_is_typed_at_every_motive() {
    let src = format!(
        "{NAT}data Fin : ℕ → Type 0 where\n  fz : {{n : ℕ}} → Fin (suc n)\n  fs : {{n : ℕ}} → Fin n → Fin (suc n)\nabbrev no : Fin zero → Bool\nno x = elim x [ ]\nabbrev yes : Fin (suc zero) → Bool\nyes x = elim x [ ]\n"
    );
    let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let decl = |n: &str| c.decls.iter().find(|d| d.name == n).expect(n);
    assert!(decl("no").errors.is_empty(), "{:?}", decl("no").errors);
    assert_eq!(decl("yes").errors[0].kind.name(), "MissingCases");
}

#[test]
fn nested_patterns_inside_an_elim_split_over_its_own_binders() {
    // a nested constructor pattern inside an `elim` expression is a split over what
    // the expression itself bound: the enclosing case's fields (the outer `cons`'s length) are
    // solved per inner case as in the clause form — in a bare `elim`, under `as` on a named variable, on a
    // sibling field and on a λ-bound scrutinee, and at a constructor's own field. Where an inner pattern would solve
    // what is bound OUTSIDE the expression, the match is written by clauses
    let v3 = "abbrev v3 : Vec ℕ (suc (suc (suc zero)))\nv3 = cons {n = suc (suc zero)} (suc zero) (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil))\n";
    let src = format!(
        "{NAT}{VEC}{v3}
abbrev g : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
g v = elim v as (λ _ _. ℕ) [ nil ↦ zero | cons y nil ↦ suc zero | cons y (cons z zs) ↦ suc (suc zero) ]

abbrev f : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
f = elim [ nil ↦ zero | cons y nil ↦ suc zero | cons y (cons z zs) ↦ suc (suc zero) ]

abbrev f2 : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
f2 nil = zero
f2 (cons x xs) = elim xs as (λ _ _. ℕ) [ nil ↦ suc zero | cons y nil ↦ suc (suc zero) | cons y (cons z zs) ↦ zero ]

abbrev g2 : (A : Type 0) → (k : ℕ) → Vec A k → ℕ
g2 = λ A k u. elim u as (λ _ _. ℕ) [ nil ↦ zero | cons y nil ↦ suc zero | cons y (cons z zs) ↦ suc (suc zero) ]

data BoxS : Type 0 where
  bs : (m : ℕ) → Vec ℕ (suc m) → BoxS
abbrev sec2 : (n : ℕ) → Vec ℕ (suc n) → ℕ
sec2 n (cons y nil) = y
sec2 n (cons y (cons z zs)) = z
abbrev sec3 : BoxS → ℕ
sec3 (bs n (cons y nil)) = y
sec3 (bs n (cons y (cons z zs))) = z
abbrev sec4 : BoxS → ℕ
sec4 b = elim b [ bs n (cons y nil) ↦ y | bs n (cons y (cons z zs)) ↦ z ]

abbrev sec : {{A : Type 0}} {{n : ℕ}} → (v : Vec A (suc (suc n))) → ℕ
sec {{A}} {{n}} v = elim v as (λ k w. ℕ) [ cons x (cons y ys) ↦ suc zero | cons x nil ↦ zero | nil ↦ zero ]

data W3 (n : ℕ) : Type 0 where
  w3 : Vec ℕ n → W3 n
abbrev fl : (k : ℕ) → W3 k → ℕ
fl k (w3 nil) = zero
fl k (w3 (cons y ys)) = y

data T : ℕ → Type 0 where
  leaf : T zero
  node : {{m : ℕ}} → (k : ℕ) → Vec ℕ k → T (suc m)
abbrev gt : {{m : ℕ}} → T (suc m) → ℕ
gt t = elim t [ node k nil ↦ zero | node k (cons x xs) ↦ x ]

abbrev r : Vec ℕ (suc (suc (suc (suc (suc zero)))))
r = cons {{n = suc (suc (suc (suc zero)))}} (g {{A = ℕ}} {{n = suc (suc (suc zero))}} v3) (cons {{n = suc (suc (suc zero))}} (f {{A = ℕ}} {{n = suc (suc (suc zero))}} v3) (cons {{n = suc (suc zero)}} (f2 {{A = ℕ}} {{n = suc (suc (suc zero))}} v3) (cons {{n = suc zero}} (sec2 (suc (suc zero)) v3) (cons {{n = zero}} (sec3 (bs (suc (suc zero)) v3)) nil))))
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(
        c.accepted(),
        "{:#?}",
        c.decls
            .iter()
            .filter(|d| !d.errors.is_empty())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        nf(&src, "r"),
        "cons {n = suc (suc (suc (suc zero)))} (suc (suc zero)) (cons {n = suc (suc (suc zero))} (suc (suc zero)) (cons {n = suc (suc zero)} zero (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc zero)) nil))))"
    );
}

#[test]
fn an_argument_of_an_empty_indexed_family_is_split_by_an_absurd_clause() {
    // an absurd clause at an INDEXED family with no constructor, at variable indices and at others (matches §4.8).
    let src = format!(
        "{NAT}
data E0 (a : ℕ) : ℕ → Type 0 where
abbrev hb : Bool → (n : ℕ) → E0 zero n → Bool
hb true n e = true
hb false n e = elim e [ ]
abbrev hc : Bool → (n : ℕ) → E0 zero (suc n) → Bool
hc true n e = true
hc false n e = elim e [ ]
data Bot : Type 0 where
abbrev h : Bool → E0 (suc zero) (suc zero) → Bot
h true e = elim e [ ]
h false e = elim e [ ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(
        c.accepted(),
        "{:#?}",
        c.decls
            .iter()
            .filter(|d| !d.errors.is_empty())
            .collect::<Vec<_>>()
    );
}

#[test]
fn review_pins_for_elim_expressions() {
    let v3 = "abbrev v3 : Vec ℕ (suc (suc (suc zero)))\nv3 = cons {n = suc (suc zero)} (suc zero) (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil))\n";
    // three patterns deep in a LOCAL elim, a field solved by an inner split's equations
    // and NAMED in the body denotes its current solution,
    // as in the clause form — under `as`, on a named variable and on a
    // compound scrutinee
    let cases = "[ nil ↦ nil | cons {n = m} y nil ↦ cons {n = m} y nil | cons {n = m} y (cons {n = k} z nil) ↦ cons {n = m} y (cons {n = k} z nil) | cons {n = m} y (cons {n = k} z (cons {n = j} w ws)) ↦ cons {n = m} y (cons {n = k} z (cons {n = j} w ws)) ]";
    let src = format!(
        "{NAT}{VEC}{v3}
abbrev idv : {{n : ℕ}} → Vec ℕ n → Vec ℕ n
idv v = v
abbrev idA : (n : ℕ) → Vec ℕ n → Vec ℕ n
idA n v = elim v as (λ i u. Vec ℕ i) {cases}
abbrev idK : (n : ℕ) → Vec ℕ n → Vec ℕ n
idK n v = elim (idv {{n = n}} v) as (λ i u. Vec ℕ i) {cases}
abbrev r : Vec ℕ (suc (suc (suc zero)))
r = idA (suc (suc (suc zero))) (idK (suc (suc (suc zero))) v3)
"
    );
    assert_eq!(
        nf(&src, "r"),
        "cons {n = suc (suc zero)} (suc zero) (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil))"
    );
}

#[test]
fn an_elim_at_an_index_that_is_a_recursive_calls_value_means_the_same_compiled_and_as_written() {
    // While a function is compiled its recursive calls are induction hypotheses, that is variables; as written they are applications. An `elim`
    // in a body solves nothing that is bound outside it (matches §12), so it takes one form at both, and has one verdict.
    let src = format!(
        "{NAT}{VEC}
data F3 : ℕ → Type 0 where
  fc : {{n : ℕ}} → F3 n
abbrev f : {{n : ℕ}} → Vec ((k : ℕ) → F3 k) n → ℕ
f nil = zero
f (cons x xs) = elim (x (f xs)) [ fc ↦ suc (f xs) ]

data F2 : ℕ → Type 0 where
  fa : {{n : ℕ}} → F2 n
  fb : {{n : ℕ}} → F2 (suc n)
abbrev gz : (k : ℕ) → F2 k
gz k = fa {{n = k}}
abbrev g : {{n : ℕ}} → Vec ℕ n → ℕ
g nil = zero
g (cons x xs) = elim (gz (g xs)) [ fa ↦ suc (g xs) | fb ↦ zero ]

data Q : ℕ → Type 0 where
  qa : (k : ℕ) → Q k
  q1 : Q (suc zero)
abbrev mk : (k : ℕ) → Q k
mk k = qa k
abbrev fa1 : ℕ → ℕ
fa1 zero = zero
fa1 (suc zero) = elim (mk (fa1 zero)) [ qa k ↦ suc k | q1 ↦ suc zero ]
fa1 (suc (suc m)) = suc (fa1 (suc m))
abbrev f7 : ((a k : ℕ) → Vec (Q a) k) → {{n : ℕ}} → Vec Bool n → ℕ
f7 mkv nil = zero
f7 mkv (cons {{n = m}} x xs) = elim (mkv (f7 mkv xs) m) [ nil ↦ zero | cons y ys ↦ suc zero ]

data W : ℕ → Type 0 where
  w0 : W zero
  ws : {{m : ℕ}} → W m → ((k : ℕ) → Q k) → W (suc m)
abbrev cnt : (n : ℕ) → W n → ℕ
cnt n w0 = zero
cnt n (ws {{m}} x mk) = elim (mk (cnt m x)) [ qa k ↦ suc k | q1 ↦ zero ]
abbrev cnt2 : (n : ℕ) → W n → ℕ
cnt2 n w0 = zero
cnt2 n (ws {{m}} x mk) = let u : Q (cnt2 m x) = mk (cnt2 m x) in elim u [ qa k ↦ suc k | q1 ↦ zero ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let verdicts = ["f", "g", "fa1", "f7", "cnt", "cnt2"].map(|n| {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        d.errors.first().map(|e| e.kind.name())
    });
    let stuck = || Some("IndexEquationNotSolved".to_string());
    assert_eq!(
        verdicts,
        [None, stuck(), stuck(), stuck(), stuck(), stuck()]
    );
    // a call's value elsewhere in a type is no trouble, nor is the same match made by clauses
    let fine = format!(
        "{NAT}{VEC}
data Id' (A : Type 0) (a : A) : A → Type 0 where
  refl' : Id' A a a
abbrev myrefl : (a : ℕ) → Id' ℕ a a
myrefl a = refl'
abbrev pick : (a b : ℕ) → Id' ℕ a b → ℕ
pick a b p = a
abbrev m : {{n : ℕ}} → Vec ℕ n → ℕ
m nil = zero
m (cons x xs) = suc (pick (m xs) (m xs) (myrefl (m xs)))
data Q : ℕ → Type 0 where
  qa : (k : ℕ) → Q k
  q1 : Q (suc zero)
abbrev mk : (k : ℕ) → Q k
mk k = qa k
abbrev at : (j : ℕ) → Q j → ℕ
at j (qa k) = suc k
at j q1 = zero
abbrev fd1 : ℕ → ℕ → ℕ
fd1 zero y = y
fd1 (suc zero) y = at (fd1 zero y) (mk (fd1 zero y))
fd1 (suc (suc m)) y = suc (fd1 (suc m) y)
abbrev r : Vec ℕ (suc (suc zero))
r = cons {{n = suc zero}} (m {{n = suc (suc zero)}} (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil))) (cons {{n = zero}} (fd1 (suc zero) (suc (suc zero))) nil)
"
    );
    assert_eq!(
        nf(&fine, "r"),
        "cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil)"
    );
}

/// An `elim` on something whose type has an index that is no variable is made by index equations. The compiled term that a refusal shows pastes back, and is read as the same term: the
/// refusal of the pasted text is the same to the letter. So whatever the scrutinee is: an application, a projection, a definition, a variable, or what a bare `elim` is applied to.
#[test]
fn the_compiled_elim_that_a_refusal_shows_pastes_back() {
    let refusal = |index: &str| {
        let text = format!(
            "{NAT}data Q : ℕ → Type 0 where\n  q : (k : ℕ) → Q k\n\nqq : Q (suc zero)\nqq = q (suc zero)\n\n\
             bad : (mk : (k : ℕ) → Q k) (r : Q (suc zero) × ℕ) (v : Q (suc zero)) → Prim.Id ℕ ({index}) zero\nbad mk r v = Prim.refl\n"
        );
        first_error(&text, "bad")
    };
    for written in [
        "elim (mk (suc zero)) [ q k ↦ suc k ]",
        "elim r.0 [ q k ↦ suc k ]",
        "elim qq [ q k ↦ suc k ]",
        "let g : Q (suc zero) → ℕ = elim [ q k ↦ suc k ] in g (mk (suc zero))",
        "let g : (w : Q (suc zero)) → ℕ = elim [ q k ↦ suc k ] in g (mk (suc zero))",
        "elim v [ q k ↦ suc k ]",
    ] {
        let (kind, said) = refusal(written);
        assert_eq!(kind, "TypeMismatch", "{written}: {said}");
        let shown = said.split('`').nth(3).expect("the index");
        assert_eq!(refusal(shown), (kind, said.clone()), "{written}");
    }
}

/// An `elim` whose cases have a constructor pattern at what is no data type: at the scrutinee, which is no variable; at a field; at the value that a bare `elim` matches.
#[test]
fn a_constructor_pattern_at_no_data_type_is_refused_in_an_elims_cases() {
    let text = format!(
        "{NAT}data B : Type 0 where\n  bb : (ℕ → ℕ) → B\n\n\
         at-it : (ℕ → ℕ → ℕ) → ℕ\nat-it mk = elim (mk (suc zero)) [ zero ↦ zero | suc n ↦ n ]\n\n\
         in-it : (ℕ → B) → ℕ\nin-it mk = elim (mk (suc zero)) [ bb zero ↦ zero | bb (suc n) ↦ n ]\n\n\
         unnamed : (ℕ → ℕ → ℕ) → ℕ\nunnamed mk = (let g : (ℕ → ℕ) → ℕ = elim [ zero ↦ zero | suc n ↦ n ] in g) (mk zero)\n\n\
         named : (ℕ → ℕ → ℕ) → ℕ\nnamed mk = (let g : (u : ℕ → ℕ) → ℕ = elim [ zero ↦ zero | suc n ↦ n ] in g) (mk zero)\n\n\
         long : (ℕ → ℕ → ℕ) → ℕ\nlong mk = elim (mk (suc (suc (suc (suc (suc (suc (suc zero)))))))) [ zero ↦ zero | suc n ↦ n ]\n"
    );
    for name in ["at-it", "in-it", "long"] {
        let (kind, said) = first_error(&text, name);
        assert_eq!(kind, "ExpectedDataType", "{said}");
    }
    // (a bare `elim` is refused for the type that is expected of it)
    for name in ["unnamed", "named"] {
        let (kind, said) = first_error(&text, name);
        assert_eq!(kind, "ExpectedFunctionType", "{said}");
        assert!(
            said.contains("and that argument's type, `ℕ → ℕ`, is a function type"),
            "{said}"
        );
    }
}

#[test]
fn in_the_cases_of_a_local_elim_an_index_variable_is_still_the_contexts() {
    // a local elim's motive binds an index of its own: in the cases `k` is still the context's
    // variable (matches §12.2) — `fz {{n = k}}` does not fit the nil case's goal
    // `Fin (suc zero)`, `fz {{n = zero}}` does
    let fin = "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n";
    let src = format!(
        "{NAT}{VEC}{fin}abbrev g : (A : Type 0) → (k : ℕ) → Vec A k → Fin (suc k)\ng = λ A k u. elim u as (λ k' _. Fin (suc k')) [ nil ↦ fz {{n = zero}} | cons {{n = m}} _ _ ↦ fz {{n = suc m}} ]\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    let src = format!(
        "{NAT}{VEC}{fin}abbrev g : (A : Type 0) → (k : ℕ) → Vec A k → Fin (suc k)\ng = λ A k u. elim u as (λ k' _. Fin (suc k')) [ nil ↦ fz {{n = k}} | cons {{n = m}} _ _ ↦ fz {{n = suc m}} ]\n"
    );
    let (kind, msg) = first_error(&src, "g");
    assert!(
        kind == "IndexMismatch" || kind == "TypeMismatch",
        "{kind}: {msg}"
    );
    // recursion through the enclosing CLAUSE split from inside a nested case of a local elim
    let src = format!(
        "{NAT}{VEC}
abbrev f : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
f nil = zero
f (cons x xs) = elim xs as (λ _ _. ℕ) [ nil ↦ suc (f xs) | cons y nil ↦ suc (f xs) | cons y (cons z zs) ↦ suc (f xs) ]
abbrev t : ℕ
t = f {{A = ℕ}} {{n = suc (suc (suc zero))}} (cons {{n = suc (suc zero)}} zero (cons {{n = suc zero}} zero (cons {{n = zero}} zero nil)))
"
    );
    assert_eq!(nf(&src, "t"), "suc (suc (suc zero))");
}

#[test]
fn a_structural_calls_matched_argument_is_a_checked_term() {
    // the argument a structural call is matched by is elaborated and compared with the
    // node's instance, so a named field the constructor lacks, one given twice, or one after the
    // explicit arguments is the error it is anywhere — not silently the hypothesis
    // (the implicit field is the index, so that it is determined at its declaration, §4.11)
    let t = "data T : ℕ → Type 0 where\n  leaf : T zero\n  node : {k : ℕ} → T k → T (suc k)\n";
    let ok = format!(
        "{NAT}{t}abbrev d0 : {{n : ℕ}} → T n → ℕ\nd0 leaf = zero\nd0 (node {{k = k}} leaf) = suc zero\nd0 (node {{k = k}} (node {{k = j}} t)) = suc (d0 (node {{k = j}} t))\n"
    );
    let c = crate::session::check_file(&ok, antt_terms::StackBudget::UNLIMITED);
    assert!(c.accepted(), "{:?}", c.decls);
    for bad in [
        "d (node {k = j} {bogus = leaf} t)",
        "d (node {k = zero} {k = j} t)",
        "d (node t {k = j})",
    ] {
        let src = format!(
            "{NAT}{t}abbrev d : {{n : ℕ}} → T n → ℕ\nd leaf = zero\nd (node {{k = k}} leaf) = suc zero\nd (node {{k = k}} (node {{k = j}} t)) = suc ({bad})\n"
        );
        let (kind, msg) = first_error(&src, "d");
        assert_eq!(kind, "TypeMismatch", "{bad}: {msg}");
    }
}

#[test]
fn a_goal_in_an_absurd_clauses_block_shows_live_binders_only() {
    let src = format!(
        "{NAT}data Fin : ℕ → Type 0 where\n  fz : {{n : ℕ}} → Fin (suc n)\n\nf : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\n  where\n    e : ℕ\n    e = ?h\nf (suc n) i = zero\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
    assert_eq!(f.goals[0].context_text(), "i : Fin 0");
}

#[test]
fn goal_contexts_under_matches_show_live_binders_only() {
    // (matches §20.7a) a hole's context under the clause compiler lists the
    // LIVE binders only, shows a named index variable the match determined or solved as a
    // definition with its value, names binders as the SURFACE scope has them — what the body can
    // write keeps its name exactly, the rest is primed around it and marked — and uses one naming
    // for the lines, the goal, the `given` clause and the probe
    let fin = "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n";
    let src = format!(
        "{NAT}{VEC}{fin}
abbrev hd : {{A : Type 0}} → (n : ℕ) → Vec A n → A → A
hd n nil d = {{! !}}
hd n (cons {{n = k}} x xs) d = {{! !}}

abbrev vlast : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
vlast = elim [ cons {{n = k}} x xs ↦ {{! !}} ]

data D : ℕ → Type 0 where
  d0 : D (suc zero)
  ds : {{m : ℕ}} → D (suc m) → D (suc (suc m))
abbrev depth : (n : ℕ) → D (suc n) → ℕ
depth n d0 = zero
depth n (ds {{m}} x) = {{! !}}

data W : ℕ → Type 0 where
  w : (m : ℕ) → W m
abbrev f4 : (n : ℕ) → Vec ℕ n → W n
f4 n nil = w n
f4 n (cons a u) = {{! !}}

abbrev up : {{n : ℕ}} → Fin n → Fin (suc n)
up fz = fz
up (fs i) = {{! i !}}

abbrev len : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ
len = elim [ nil ↦ {{! !}} | cons x xs ↦ zero ]

abbrev sh : ℕ → ℕ → ℕ
sh x y = elim y [ zero ↦ x | suc x ↦ {{! x !}} ]
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let goals = |name: &str| {
        c.decls
            .iter()
            .find(|d| d.name == name)
            .expect(name)
            .goals
            .iter()
            .map(|g| {
                (
                    g.context_text(),
                    g.goal_text(),
                    g.probe_error().map(str::to_string),
                )
            })
            .collect::<Vec<_>>()
    };
    // rule 2: the determined index (named `n` by the clause) as a definition, the matched vector
    // gone, the hypothesis (which no name reaches) not listed; the unwritten implicit keeps its name, marked unwritable
    let hd = goals("hd");
    assert_eq!(
        hd[0].0, "A : Type 0  (not in scope)\nd : A\nn ≔ 0 : ℕ",
        "{}",
        hd[0].0
    );
    assert_eq!(
        hd[1].0, "A : Type 0  (not in scope)\nk : ℕ\nx : A\nxs : Vec A k\nd : A\nn ≔ suc k : ℕ",
        "{}",
        hd[1].0
    );
    // rule 3 in a chain: none of the unifier's binders (e1, e2, q1, α, re-bound copies); the
    // implicit that solves the field `k` goes by that name
    let vl = goals("vlast");
    assert!(
        vl[0].0 == "A : Type 0  (not in scope)\nx : A\nk : ℕ\nxs : Vec A k"
            && !vl[0].0.contains("e2")
            && !vl[0].0.contains('α'),
        "{}",
        vl[0].0
    );
    assert_eq!(vl[0].1, "A");
    // rule 3 by clauses: the argument the clause names `n`, solved through the equations
    let dp = goals("depth");
    assert!(
        dp[0].0 == "m : ℕ\nx : D (suc m)\nn ≔ suc m : ℕ",
        "{}",
        dp[0].0
    );
    // a constructor's implicit field named like the user's argument takes the prime; the user's
    // `n` is `n`, in its line and in the goal
    let f4 = goals("f4");
    assert_eq!(
        f4[0].0, "n' : ℕ  (not in scope)\na : ℕ\nu : Vec ℕ n'\nn ≔ suc n' : ℕ",
        "{}",
        f4[0].0
    );
    assert_eq!(f4[0].1, "W (suc n')");
    // the probe speaks the same names as the lines
    let up = goals("up");
    assert!(up[0].0.ends_with("\ni : Fin n'"), "{}", up[0].0);
    assert_eq!(up[0].1, "Fin (suc (suc n'))");
    assert!(
        up[0]
            .2
            .as_deref()
            // (and says which of them the text does not name)
            .is_some_and(|p| p.contains("but this has type `Fin n'` — `n'` is not in scope here, ")),
        "{:?}",
        up[0].2
    );
    // a chain's adopted implicits are its own binders: the index the nil case determined is not
    // listed a second time as it stood before
    let len = goals("len");
    assert_eq!(len[0].0, "A : Type 0  (not in scope)", "{}", len[0].0);
    // shadowing follows the surface: the `x` the hole can write is `x`, the outer one is
    // primed; the matched `y` is listed saying what it is here
    let sh = goals("sh");
    assert!(
        sh[0]
            .0
            .starts_with("x' : ℕ  (not in scope: a nearer `x` hides it; bind that one under another name)\ny : ℕ  (matched by the enclosing `elim y`")
            && sh[0].0.ends_with("\nx : ℕ"),
        "{}",
        sh[0].0
    );
    // a hypothesis the ENCLOSING case named stays listed inside a nested `elim` (it is in scope)
    let src = format!(
        "{NAT}{VEC}abbrev vsum : {{n : ℕ}} → Vec ℕ n → ℕ\nvsum = elim [ nil ↦ zero | cons x (xs → h) ↦ elim xs as (λ _ _. ℕ) [ nil ↦ {{! h !}} | cons y (ys → h2) ↦ zero ] ]\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "vsum").expect("vsum");
    assert!(
        d.goals[0].context_text().ends_with("\nh : ℕ"),
        "{}",
        d.goals[0].context_text()
    );
    // a `_` pattern names nothing: its binder keeps the signature's name, unwritable
    let src = format!(
        "{NAT}abbrev t1 : (n : ℕ) → (m : ℕ) → ℕ\nt1 _ zero = {{! !}}\nt1 _ (suc k) = zero\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "t1").expect("t1");
    assert_eq!(d.goals[0].context_text(), "n : ℕ  (not in scope)");
    // a local named like a global keeps its name, and the global that it hides is written whole
    let src = format!(
        "{NAT}{VEC}abbrev two : ℕ\ntwo = suc (suc zero)\nabbrev k1 : (m : ℕ) → Vec ℕ two → Vec ℕ two\nk1 two v = {{! v !}}\n"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "k1").expect("k1");
    assert!(
        d.goals[0].context_text().starts_with("two : ℕ\n")
            && (d.goals[0].context_text()).ends_with(&format!("\nv : Vec ℕ {}", super::own("two"))),
        "{}",
        d.goals[0].context_text()
    );
}

#[test]
fn goal_contexts_lets_and_faces() {
    // a user's `let` shows its value as written, never normalized for display (a 2^20-deep
    // numeral here); a `given` clause is printed by the goal's names
    let src = format!(
        "{NAT}infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
abbrev pow : ℕ → ℕ
pow zero = suc zero
pow (suc n) = dbl (pow n)
abbrev twenty : ℕ
twenty = pow (suc (suc (suc (suc zero)))) + suc (suc (suc (suc zero)))
abbrev big : ℕ → ℕ
big x = let b : ℕ = pow twenty + x in {{! !}}

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev gv : (i : ℕ) → (k : 𝕀) → S¹ [ ]
gv zero = λ i. hcom 0 1 base [ i = 0 ↦ j. {{! !}} | i = 1 ↦ j. base ]
gv (suc m) = λ i. base
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let context = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        d.goals[0].context_text().clone()
    };
    assert_eq!(context("big"), "x : ℕ\nb ≔ pow twenty + x : ℕ");
    // a chain of lets is shown as written, each by the earlier names (no inlining)
    let src2 = format!(
        "{NAT}infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nabbrev lets : ℕ → ℕ\nlets x = let a0 : ℕ = suc x in let a1 : ℕ = a0 + a0 in let a2 : ℕ = a1 + a1 in {{! a2 !}}\n"
    );
    let c2 = crate::session::check_file(&src2, antt_terms::StackBudget::UNLIMITED);
    let d = c2.decls.iter().find(|d| d.name == "lets").expect("lets");
    assert_eq!(
        d.goals[0].context_text(),
        "x : ℕ\na0 ≔ suc x : ℕ\na1 ≔ a0 + a0 : ℕ\na2 ≔ a1 + a1 : ℕ"
    );
    // (the assumed face written variable-first, as faces are declared; the tube must meet the cap
    // `base` at `j = 0`, its boundary)
    assert_eq!(
        context("gv"),
        "i : 𝕀\nj : 𝕀\ngiven i = 0\nboundary j = 0 ↦ base"
    );
}

/// The term is the same whether a level is written, left blank, or a parameter that is instantiated later.
#[test]
fn a_match_does_not_turn_on_a_level() {
    const PAIRS: &str = "data At {ℓ} : Type ℓ where
  at : At

data Two {ℓ} : Type ℓ where
  yes no : Two

data Big : Type 1 where
  leaf : Big
  node : Big → Big

data Same : Big → Big → Type 1 where
  same : (x : Big) → Same x x

one {ℓ} : At {ℓ} → ℕ
one x = zero

both {ℓ} : At {ℓ} → At {ℓ} → ℕ
both x y = zero

refuted {ℓ} : (Id (Two {ℓ}) yes no → ℕ) → At {ℓ} → ℕ
refuted f x = zero

mod _ (a0 : At {0}) (a1 : At {1}) (e : Same leaf (node leaf)) (d : Same (node leaf) (node leaf)) where
  by_a_later_argument : Id ℕ (both (elim e [ ]) a1) (both {1} (elim e [ ]) a1)
  by_a_later_argument = refl

  at_one_constructor
    : Id ℕ (both (elim d [ same x ↦ at ]) a1) (both {1} (elim d [ same x ↦ at ]) a1)
  at_one_constructor = refl

  by_the_case : Id ℕ (one (elim d [ same x ↦ a1 ])) (one {1} (elim d [ same x ↦ a1 ]))
  by_the_case = refl

  by_the_body
    : Id ℕ (let x : At = elim e [ ] in both x a1) (let x : At {1} = elim e [ ] in both x a1)
  by_the_body = refl

  of_the_index : Id ℕ (refuted (λ q. elim q [ ]) a0) (refuted {0} (λ q. elim q [ ]) a0)
  of_the_index = refl

abbrev at_any {ℓ} : Id (Two {ℓ}) yes no → ℕ
at_any q = elim q [ ]

abbrev at_zero : Id (Two {0}) yes no → ℕ
at_zero q = elim q [ ]

an_instance : (q : Id (Two {0}) yes no) → Id ℕ (at_any {0} q) (at_zero q)
an_instance q = refl

abbrev into_any {ℓ} : Same (node leaf) (node leaf) → At {ℓ}
into_any (same x) = at

abbrev into_one : Same (node leaf) (node leaf) → At {1}
into_one (same x) = at

an_instance_of_the_goal
  : (d : Same (node leaf) (node leaf)) → Id (At {1}) (into_any {1} d) (into_one d)
an_instance_of_the_goal d = refl
";
    antt_terms::with_large_stack(|_| {
        let src = format!("{NAT}{PAIRS}");
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for d in &c.decls {
            let admitted = d.status == crate::session::Status::Admitted;
            assert!(admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

const CIRCLE: &str = "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n";

#[test]
fn path_constructor_cases_in_elim() {
    // a path constructor's case binds its dimensions after its fields and is a cube over them;
    // the kernel's method type prescribes its faces (the boundary's eliminations)
    let src = format!(
        "{NAT}{CIRCLE}
abbrev const : S¹ → ℕ
const = elim [ base ↦ zero | loop i ↦ zero ]
abbrev idS : S¹ → S¹
idS = elim [ base ↦ base | loop i ↦ loop i ]
abbrev at0 : S¹
at0 = idS (loop 0)
abbrev line : (i : 𝕀) → S¹
line i = idS (loop i)

data T² : Type 0 where
  pt : T²
  p : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]
abbrev toS : T² → S¹
toS = elim [ pt ↦ base | p i ↦ loop i | q _ ↦ base | surf i j ↦ loop i ]

data Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  squash : (x y : Tr A) → (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]
abbrev rec : (A P : Type 0) → ((u v : P) → Path {{0}} P u v) → (A → P) → Tr A → P
rec A P prop f = elim [ inc a ↦ f a | squash (x → hx) (y → hy) i ↦ prop hx hy i ]

abbrev loopy : (s : S¹) → Path {{0}} S¹ s s
loopy = elim [ base ↦ λ _. base | loop i ↦ λ _. loop i ]

data Wrap : Type 0 where
  w : S¹ → ℕ → Wrap
abbrev unwrap : Wrap → ℕ
unwrap = elim [ w base n ↦ n | w (loop i) n ↦ n ]

data V2 : ℕ → Type 0 where
  vn : V2 zero
  vc : (n : ℕ) → S¹ → V2 n → V2 (suc n)
abbrev hdS : V2 (suc zero) → S¹
hdS = elim [ vc n base xs ↦ base | vc n (loop i) xs ↦ loop i ]
abbrev u : S¹
u = hdS (vc zero (loop 0) vn)
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(
        c.accepted(),
        "{:?}",
        c.decls
            .iter()
            .filter(|d| !d.errors.is_empty())
            .collect::<Vec<_>>()
    );
    assert_eq!(nf(&src, "at0"), "base");
    assert_eq!(nf(&src, "line"), "λ (i : 𝕀). loop i");
    assert_eq!(nf(&src, "u"), "base");
}

#[test]
fn path_constructor_case_errors() {
    // the cube must restrict to the point cases' values at its faces (the kernel's premise on
    // the abstraction); a dimension is bound, never matched; the dimensions must be written; a
    // missing path case is listed with its dimension
    let (kind, msg) = first_error(
        &format!("{NAT}{CIRCLE}abbrev f : S¹ → ℕ\nf = elim [ base ↦ zero | loop i ↦ suc zero ]\n"),
        "f",
    );
    assert_eq!(kind, "BoundaryMismatch", "{msg}");
    assert!(
        msg.contains("the case `loop i` gives `1`, where `0` is wanted"),
        "{msg}"
    );
    let (kind, msg) = first_error(
        &format!("{NAT}{CIRCLE}abbrev f : S¹ → ℕ\nf = elim [ base ↦ zero | loop zero ↦ zero ]\n"),
        "f",
    );
    assert_eq!(kind, "TypeMismatch", "{msg}");
    assert!(
        msg.contains("it is a dimension, which a pattern binds and does not match"),
        "{msg}"
    );
    let (kind, msg) = first_error(
        &format!("{NAT}{CIRCLE}abbrev f : S¹ → ℕ\nf = elim [ base ↦ zero | loop ↦ zero ]\n"),
        "f",
    );
    assert_eq!(kind, "ConstructorArity", "{msg}");
    assert!(msg.contains("write one pattern after `loop`"), "{msg}");
    let (kind, msg) = first_error(
        &format!("{NAT}{CIRCLE}abbrev f : S¹ → ℕ\nf = elim [ base ↦ zero ]\n"),
        "f",
    );
    assert_eq!(kind, "MissingCases", "{msg}");
    assert!(msg.contains("loop _ ↦ …"), "{msg}");
    // a named implicit written after the dimensions
    let (kind, msg) = first_error(
        &format!(
            "{NAT}data Q : ℕ → Type 0 where\n  qp : {{n : ℕ}} → Q n\n  ql : {{n : ℕ}} → (i : 𝕀) → Q n [ i = 0 ↦ qp {{n = n}} | i = 1 ↦ qp {{n = n}} ]\nabbrev f : (k : ℕ) → Q k → ℕ\nf k = elim [ qp {{n = m}} ↦ zero | ql i {{n = m}} ↦ zero ]\n"
        ),
        "f",
    );
    assert_eq!(kind, "ConstructorArity", "{msg}");
    assert!(
        msg.contains("`{n = …}` is written too late") && msg.contains("move `{n = …}` left"),
        "{msg}"
    );
    // a hole in a path case lists the dimension
    let c = crate::session::check_file(
        &format!("{NAT}{CIRCLE}abbrev f : S¹ → ℕ\nf = elim [ base ↦ zero | loop i ↦ {{! !}} ]\n"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    // … and the values the case must take at the faces
    assert_eq!(
        d.goals[0].context_text(),
        "i : 𝕀\nboundary i = 0 ↦ 0 | i = 1 ↦ 0"
    );
    // an unnamed hypothesis as a face's value is not a term the body can write, and an `elim` expression has no function to
    // call: the hypothesis has a line, which says whose it is and how to name it (docs/elaborator/matches/ §20.7a); a named one
    // is shown
    let c = crate::session::check_file(
        &format!(
            "{NAT}{CIRCLE}data Tr (A : Type 0) : Type 0 where\n  inc : A → Tr A\n  squash : (x y : Tr A) → (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]\nabbrev idT : (A : Type 0) → Tr A → Tr A\nidT A = elim [ inc a ↦ inc a | squash (x → hx) y i ↦ {{! !}} ]\n"
        ),
        antt_terms::StackBudget::UNLIMITED,
    );
    let d = c.decls.iter().find(|d| d.name == "idT").expect("idT");
    assert!(
        d.goals[0].context_text().ends_with(
            "hy : Tr A  (not in scope: the induction hypothesis of `y`; name it: `(y → hy)`)\ni : 𝕀\nboundary i = 0 ↦ hx | i = 1 ↦ hy"
        ),
        "{}",
        d.goals[0].context_text()
    );
}

#[test]
fn nested_patterns_are_not_exponential_in_their_depth() {
    // (matches §11.5 as built) a dead hypothesis — unreachable by a call, unnamed — is not re-bound
    // by later splits, so a d-deep nested pattern lowers to a term linear in d, not 2^d: the
    // printed definition at depth 12 is well under three times the one at depth 6
    fn deep(d: usize) -> String {
        let mut s = format!("{NAT}{VEC}abbrev f : {{n : ℕ}} → Vec ℕ n → ℕ\n");
        for k in 0..=d {
            let mut pat = if k == d {
                "rest".to_string()
            } else {
                "nil".to_string()
            };
            for j in (1..=k).rev() {
                pat = format!("(cons a{j} {pat})");
            }
            if k == 0 {
                pat = "nil".into();
            }
            s += &format!("f {pat} = zero\n");
        }
        s
    }
    let small = nf(&deep(6), "f").len();
    let large = nf(&deep(12), "f").len();
    assert!(
        large < 3 * small,
        "depth 6: {small} chars, depth 12: {large} chars"
    );
}

/// A goal's display does not read back a prescribed face whose value is stuck on an earlier case
/// the goal does not list (`Cx::cases_plain`). In this function of twenty clauses (twenty-two in the second run) over `T³`, `S¹`
/// and `ℕ` the unfinished cases of `pt3`, `la` and `lb` are small enough to be shown by value
/// and `sq`'s (over `CASE_SHOWN_LIMIT`) is not, so beneath `cu` the faces `k0 = 0, 1` are
/// `sq`'s constant applied; reading each back
/// with the shown cases' values inlined — a result the goal then drops for naming `sq`'s hidden constant —
/// would cost some 660,000 elaboration steps.
/// With those read-backs skipped it costs under 250,000. The text is run twice: with `sq`'s rows matching `ℕ` as
/// the others do, and with rows that match one constructor deeper, whose case is larger. Were the case to fall under the limit, it would be shown by
/// value, and the faces beneath `cu` read back up to `SHOWN_STEPS` and dropped, at some 400,000 steps.
#[test]
fn a_face_stuck_on_an_unshown_case_is_not_read_back() {
    let deeper = "\
f (sq i0 j0) base zero = zero
f (sq i0 j0) base (suc zero) = zero
f (sq i0 j0) base (suc (suc n)) = zero
f (sq i0 j0) (loop i1) zero = zero
f (sq i0 j0) (loop i1) (suc zero) = zero
f (sq i0 j0) (loop i1) (suc (suc n)) = {! !}
";
    let shallower = "\
f (sq i0 j0) base zero = zero
f (sq i0 j0) base (suc n) = zero
f (sq i0 j0) (loop i1) zero = zero
f (sq i0 j0) (loop i1) (suc n) = {! !}
";
    let text = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev id : ℕ → ℕ
id x = x
data T³ : Type 0 where
  pt3 : T³
  la lb : (i : 𝕀) → T³ [ i = 0 ↦ pt3 | i = 1 ↦ pt3 ]
  sq : (i j : 𝕀) → T³ [ i = 0 ↦ la j | i = 1 ↦ la j | j = 0 ↦ lb i | j = 1 ↦ lb i ]
  cu : (i j k : 𝕀) → T³ [ k = 0 ↦ sq i j | k = 1 ↦ sq i j ]

abbrev f : T³ → S¹ → ℕ → ℕ
f pt3 base zero = zero
f pt3 base (suc n) = id {! !}
f pt3 (loop i1) zero = zero
f pt3 (loop i1) (suc n) = zero
f (la i0) base zero = {! !}
f (la i0) base (suc n) = let a : ℕ = zero in id {! !}
f (la i0) (loop i1) zero = {! !}
f (la i0) (loop i1) (suc n) = zero
f (lb i0) base zero = zero
f (lb i0) base (suc n) = {! !}
f (lb i0) (loop i1) zero = zero
f (lb i0) (loop i1) (suc n) = id (id {! !})
THE ROWS OF sq
f (cu i0 j0 k0) base zero = zero
f (cu i0 j0 k0) base (suc n) = ?
f (cu i0 j0 k0) (loop i1) zero = {! !}
f (cu i0 j0 k0) (loop i1) (suc n) = {! !}
";
    for sq_rows in [shallower, deeper] {
        let src = text.replace("THE ROWS OF sq\n", sq_rows);
        antt_terms::with_large_stack(move |_| {
            let c = crate::session::check_file_with(
                &src,
                crate::session::CheckOptions {
                    allow_holes: true,
                    ..crate::session::CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                },
            );
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!(d.status, crate::session::Status::HasHoles, "{:?}", d.errors);
            assert_eq!(d.goals.len(), 10);
            assert!(
                d.steps.elaboration < 250_000,
                "{} elaboration steps",
                d.steps.elaboration
            );
        });
    }
}

/// A coercion in an indexed family is a value, also along a constant line. `lower` matches at indices that are no variables, so its case stands under index equations, each of which is
/// transported along what the coercion left. KNOWN PRICE: a proof by `refl` that computes through such a value meets the step limit, at a
/// derivation of size 2 as here, and of size 1.
#[test]
fn a_computation_through_a_value_that_a_coercion_moved_meets_the_limit() {
    let src = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Le : ℕ → ℕ → Type 0 where
  z≤ : {n : ℕ} → Le zero n
  s≤ : {m n : ℕ} → Le m n → Le (suc m) (suc n)

abbrev lower : {x p : ℕ} → Le (suc x) (suc p) → Le x p
lower (s≤ h) = h

abbrev height : {a b : ℕ} → Le a b → ℕ
height z≤ = zero
height (s≤ h) = suc (height h)

abbrev moved : Le (suc (suc zero)) (suc (suc zero))
moved = coe 0 1 (i. Le (suc (suc zero)) (suc (suc zero))) (s≤ (s≤ z≤))

test : Id ℕ (height (lower moved)) (suc zero)
test = refl
";
    // (the functions are admitted; it is the computation at the moved value that does not end in time. The limit here is a fiftieth of the default, which it meets too)
    antt_terms::with_large_stack(move |_| {
        let c = crate::session::check_file_with(
            src,
            crate::session::CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(1_000_000),
            ),
        );
        for d in &c.decls {
            if d.name != "test" {
                assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
            }
        }
        let d = c.decls.iter().find(|d| d.name == "test").expect("test");
        assert!(d.errors[0].limit.is_some(), "{:?}", d.errors);
    });
}

/// η takes an index equation at a record type apart a field at a time, so a wide tuple costs a polynomial in its width. Stating all the fields'
/// equations at once, each over those before it, costs 4.8 million steps at six fields and meets the step limit at seven.
#[test]
fn an_index_equation_at_a_wide_tuple_is_taken_apart_a_field_at_a_time() {
    let src = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data W : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Type 0 where
  wz : (x0 x1 x2 x3 x4 x5 x6 : ℕ) → W (x0 , x1 , x2 , x3 , x4 , x5 , x6 , zero)
  ws : (x0 x1 x2 x3 x4 x5 x6 y : ℕ) → W (x0 , x1 , x2 , x3 , x4 , x5 , x6 , suc y)

abbrev fw : (a0 a1 a2 a3 a4 a5 a6 b : ℕ) → W (a0 , a1 , a2 , a3 , a4 , a5 , a6 , suc b) → ℕ
fw a0 a1 a2 a3 a4 a5 a6 b (ws x0 x1 x2 x3 x4 x5 x6 y) = y
";
    antt_terms::with_large_stack(move |_| {
        let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "fw").expect("fw");
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
        // (measured when set: 211,531 elaboration steps and 270,763 kernel steps)
        assert!(
            d.steps.elaboration < 300_000 && d.steps.kernel < 380_000,
            "{} elaboration steps, {} kernel steps",
            d.steps.elaboration,
            d.steps.kernel
        );
    });
}

/// A boundary refusal quotes a value that is too large to show (`crate::elab::shows::SHOWN_STEPS`)
/// no further than a message's cap: a compiled case can be of any size.
#[test]
fn a_boundary_refusal_does_not_quote_a_huge_case() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data T² : Type 0 where
  pt : T²
  lq : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ j = 0 ↦ lq i | j = 1 ↦ lq i ]
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
data C : Type 0 where
  cp : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ cp n | j = 1 ↦ cp n ]
abbrev f0 : C → T² → (b2 : Bool) → D b2 → S¹
f0 (cp n0) pt true dt = base
f0 (cp n0) pt false (df n1) = base
f0 (cp n0) pt false (dl n2 i1) = ?
f0 (cp n0) (lq i1) true dt = ?
f0 (cp n0) (lq i1) false (df n2) = base
f0 (cp n0) (lq i1) false (dl n3 i2) = loop i2
f0 (cp n0) (surf i1 j2) true dt = ?
f0 (cp n0) (surf i1 j2) false (df n3) = ?
f0 (cp n0) (surf i1 j2) false (dl n4 i3) = ?
f0 (node n0) pt true dt = base
f0 (node n0) pt false (df n1) = base
f0 (node n0) pt false (dl n2 i1) = base
f0 (node n0) (lq i1) true dt = hcom 0 1 (?) [ i1 = 0 ↦ z. base | i1 = 1 ↦ z. ? ]
f0 (node n0) (lq i1) false (df n2) = loop i1
f0 (node n0) (lq i1) false (dl n3 i2) = ?
f0 (node n0) (surf i1 j2) true dt = ?
f0 (node n0) (surf i1 j2) false (df n3) = loop j2
f0 (node n0) (surf i1 j2) false (dl n4 i3) = ?
f0 (seg n1 i0) pt true dt = ?
f0 (seg n1 i0) pt false (df n2) = ?
f0 (seg n1 i0) pt false (dl n3 i2) = ?
f0 (seg n1 i0) (lq i2) true dt = ?
f0 (seg n1 i0) (lq i2) false (df n3) = ?
f0 (seg n1 i0) (lq i2) false (dl n4 i3) = ?
f0 (seg n1 i0) (surf i2 j3) true dt = ?
f0 (seg n1 i0) (surf i2 j3) false (df n4) = ?
f0 (seg n1 i0) (surf i2 j3) false (dl n5 i4) = ?
"#;
    let checked = |text: String| {
        antt_terms::with_large_stack(move |_| {
            let c = crate::session::check_file_with(
                &text,
                crate::session::CheckOptions {
                    allow_holes: true,
                    ..crate::session::CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                },
            );
            let d = c.decls.iter().find(|d| d.name == "f0").expect("f0");
            let said = (d.errors.iter())
                .find(|e| format!("{:?}", e.kind).contains("BoundaryMismatch"))
                .map(|e| e.message.finding());
            (d.status, d.errors.len(), said)
        })
    };
    let bounded = |said: &str| {
        assert!(
            said.len() < 3 * crate::report::SHOWN_CAP,
            "the refusal's message is {} bytes",
            said.len()
        );
        assert!(!said.contains(crate::elab::shows::NOT_SHOWN), "{said}");
    };
    // The sketch stands: the face that a finished clause misses lies behind holes (a listed loss).
    assert_eq!(
        checked(src.to_string()),
        (crate::session::Status::HasHoles, 0, None)
    );
    // With `base` for each hole it is refused there, and the two compiled cases are quoted whole: they are under the cap.
    let filled = src.replace("(?)", "base").replace('?', "base");
    let (status, _, said) = checked(filled);
    let said = said.unwrap_or_else(|| panic!("f0 should be refused at a face: {status:?}"));
    bounded(&said);
    assert!(
        said.contains("on the face `i1 = 0` the case `f0 (cp n0) (lq i1) b2 x5` gives `"),
        "{said}"
    );
    // A case that is over the cap: a later argument at a data type of five hundred constructors.
    let each = |line: &dyn Fn(usize) -> String| (0..500).map(line).collect::<String>();
    let big = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\
         data Big : Type 0 where\n{}abbrev f0 : S¹ → Big → ℕ\n{}{}",
        each(&|k| format!("  c{k} : Big\n")),
        each(&|k| format!("f0 base c{k} = zero\n")),
        each(&|k| format!(
            "f0 (loop i) c{k} = {}\n",
            if k == 499 { "suc zero" } else { "zero" }
        )),
    );
    let (status, _, said) = checked(big);
    let said = said.unwrap_or_else(|| panic!("f0 should be refused at a face: {status:?}"));
    bounded(&said);
    for part in [
        antt_text::print::CUT_MARKER,
        "on the face `i = 0` the case `f0 (loop i) x''` gives `elim x'' as (λ x3. ℕ) [ c0 ↦ 0 | c1 ↦ 0 | ",
        ": a clause for the path constructor `loop` must agree there with the clauses for its end points",
    ] {
        assert!(said.contains(part), "no {part:?} in: {said}");
    }
}

/// A legend explains only what the reader can see: of a text the printer cut, the metavariables
/// whose names occur in the printed part (`?3` is not found inside `?32`); a whole text keeps all.
#[test]
fn a_cut_texts_legend_keeps_only_the_metavariables_printed() {
    use antt_terms::syntax::MetaId;
    let all = || crate::elab::shows::ShownMetas {
        terms: vec![MetaId(3), MetaId(32), MetaId(7)],
        ..Default::default()
    };
    let cut = format!("suc (?32 x) (?7){}", antt_text::print::CUT_MARKER);
    let mut m = all();
    m.keep_printed(&Default::default(), &cut, |_| String::new());
    assert_eq!(m.terms, vec![MetaId(32), MetaId(7)]);
    let mut m = all();
    m.keep_printed(&Default::default(), "suc (?32 x)", |_| String::new());
    assert_eq!(m.terms, all().terms);
    // a named hole shown through a hidden entry is looked for under its name, whole: `?a` is not
    // found inside `?ab`, nor inside the printer's primed `?a'`
    let named = || crate::elab::shows::ShownMetas {
        terms: vec![MetaId(1), MetaId(2)],
        shown_as: vec![(MetaId(1), "?ab".into()), (MetaId(2), "?a".into())].into(),
        ..Default::default()
    };
    let mut m = named();
    m.keep_printed(
        &Default::default(),
        &format!("suc (?ab x) (?a' y){}", antt_text::print::CUT_MARKER),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1)]);
    let mut m = named();
    m.keep_printed(
        &Default::default(),
        &format!("suc (?ab x) (?a y){}", antt_text::print::CUT_MARKER),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1), MetaId(2)]);
    // (any character a name may hold ends the match, `-` too; a name ending at the cut counts)
    let dashed = || crate::elab::shows::ShownMetas {
        terms: vec![MetaId(1), MetaId(2)],
        shown_as: vec![(MetaId(1), "?a-b".into()), (MetaId(2), "?a".into())].into(),
        ..Default::default()
    };
    let mut m = dashed();
    m.keep_printed(
        &Default::default(),
        &format!("suc (?a-b x){}", antt_text::print::CUT_MARKER),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1)]);
    let mut m = dashed();
    m.keep_printed(
        &Default::default(),
        &format!("suc (?a-b x) ?a{}", antt_text::print::CUT_MARKER),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1), MetaId(2)]);
    // (the printer's own shape: a space before the marker)
    let mut m = dashed();
    m.keep_printed(
        &Default::default(),
        &format!("suc (?a-b x) ?a {}", antt_text::print::CUT_MARKER),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1), MetaId(2)]);
    // (`]` ends a hole's own name as `⟩` does: the printer writes both with no space after a name)
    let mut m = dashed();
    m.keep_printed(
        &Default::default(),
        &format!(
            "hcom 0 1 A [i = 0 ↦ j. ?a-b | i = 1 ↦ j. ?a] (suc{}",
            antt_text::print::CUT_MARKER
        ),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1), MetaId(2)]);
    // (`|`, `[`, `⟨` and a backtick do not: a hole's name may hold them, and the printer never
    // writes them directly after a name, so `?a` is not found inside such a name)
    for longer in ["?a|b", "?a[0", "?a⟨x", "?a`b"] {
        let mut m = crate::elab::shows::ShownMetas {
            terms: vec![MetaId(1), MetaId(2)],
            shown_as: vec![(MetaId(1), longer.into()), (MetaId(2), "?a".into())].into(),
            ..Default::default()
        };
        m.keep_printed(
            &Default::default(),
            &format!("f ({longer} x) {}", antt_text::print::CUT_MARKER),
            |_| String::new(),
        );
        assert_eq!(m.terms, vec![MetaId(1)], "{longer}");
    }
    // (the core format's printer closes `⟨…⟩` without a space: the bracket ends a hole's own name too)
    let mut m = dashed();
    m.keep_printed(
        &Default::default(),
        &format!(
            "tcoe 0 1 (z. X z) ⟨?a-b, ?a⟩ (suc{}",
            antt_text::print::CUT_MARKER
        ),
        |_| String::new(),
    );
    assert_eq!(m.terms, vec![MetaId(1), MetaId(2)]);
}

/// `Cx::cases_plain`'s look at a face's head (see the test above) does not run the program:
/// `la`'s shown case is a call of a defined function that takes a million steps to
/// unfold (`spin (pow2 20) ?`), `lb`'s case is padded over `CASE_SHOWN_LIMIT` so that some case
/// IS skipped and the head of `sq`'s and `cu`'s faces is looked at — with `Ev::force`, which
/// leaves the call folded as the read-back does. Forced to a head by unfolding, the declaration
/// ran to the default step limit and its goals were lost.
#[test]
fn looking_at_a_face_s_head_does_not_unfold_a_defined_function() {
    let pad = format!("{}{{! !}}{}", "id (".repeat(330), ")".repeat(330));
    let big = format!("{}zero{}", "suc (".repeat(20), ")".repeat(20));
    let src = format!(
        "{NAT}abbrev id : ℕ → ℕ
id x = x
abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))
abbrev pow2 : ℕ → ℕ
pow2 zero = suc zero
pow2 (suc n) = double (pow2 n)
abbrev spin : ℕ → ℕ → ℕ
spin zero x = x
spin (suc k) x = spin k x
data T³ : Type 0 where
  pt3 : T³
  la lb : (i : 𝕀) → T³ [ i = 0 ↦ pt3 | i = 1 ↦ pt3 ]
  sq : (i j : 𝕀) → T³ [ i = 0 ↦ la j | i = 1 ↦ la j | j = 0 ↦ lb i | j = 1 ↦ lb i ]
  cu : (i j k : 𝕀) → T³ [ k = 0 ↦ sq i j | k = 1 ↦ sq i j ]

abbrev f : T³ → ℕ → ℕ
f pt3 zero = zero
f pt3 (suc n) = {{! !}}
f (la i0) zero = zero
f (la i0) (suc n) = spin (pow2 ({big})) {{! !}}
f (lb i0) zero = zero
f (lb i0) (suc n) = {pad}
f (sq i0 j0) zero = zero
f (sq i0 j0) (suc n) = {{! !}}
f (cu i0 j0 k0) zero = zero
f (cu i0 j0 k0) (suc n) = {{! !}}
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = crate::session::check_file_with(
            &src,
            crate::session::CheckOptions {
                allow_holes: true,
                ..crate::session::CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            },
        );
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, crate::session::Status::HasHoles, "{:?}", d.errors);
        assert_eq!(d.goals.len(), 5);
        assert!(
            d.steps.elaboration < 1_000_000,
            "{} elaboration steps",
            d.steps.elaboration
        );
    });
}

/// A nest of flat `elim` expressions k deep costs the elaborator about k: each is the eliminator, placed directly, its cases'
/// bodies elaborated once where they stand (matches §12). The steps are
/// COUNTED, so a nest too deep for the step limit
/// is a located `ResourceLimit`, not a process that runs out of memory. The step figures are exact;
/// the ratio of processor times is a loose guard.
#[test]
fn nested_elims_cost_their_depth_and_are_refused_past_the_limit() {
    fn nest(n: usize) -> String {
        let mut body = String::new();
        for k in 1..=n {
            body += &format!("elim y{} [ zero ↦ zero | suc y{k} ↦ ", k - 1);
        }
        body += &format!("y{n}");
        body += &" ]".repeat(n);
        format!("{NAT}abbrev t : ℕ → ℕ\nt y0 = {body}\n")
    }
    fn run(n: usize, max_steps: u64) -> (std::time::Duration, crate::session::Status, u64, String) {
        antt_terms::with_large_stack(move |_| {
            let started = super::OnCpu::start();
            let c = crate::session::check_file_with(
                &nest(n),
                crate::session::CheckOptions::under(
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                        .with_max_steps(max_steps),
                ),
            );
            let took = started.elapsed();
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let msg = d
                .errors
                .first()
                .map(|e| format!("{}: {}", e.kind.name(), e.message.finding()));
            (took, d.status, d.steps.elaboration, msg.unwrap_or_default())
        })
    }
    let lim = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let fastest = |n: usize| {
        (0..3)
            .map(|_| run(n, lim))
            .min_by_key(|r| r.0)
            .expect("runs")
    };
    let (small_t, st, small_s, msg) = fastest(100);
    assert_eq!(st, crate::session::Status::Admitted, "{msg}");
    let (large_t, st, large_s, msg) = fastest(400);
    assert_eq!(st, crate::session::Status::Admitted, "{msg}");
    assert!(
        large_s < small_s * 5,
        "100 deep took {small_s} elaboration steps but 400 deep took {large_s} — more than 5×"
    );
    assert!(
        large_t < small_t * 40,
        "[needs a calm machine] 100 deep took {small_t:?} but 400 deep took {large_t:?} — more than 40×"
    );
    // 1,000 deep is admitted (70,016 steps, seventy a level)
    // — and under a limit it outgrows, refused where it stands
    let (_, st, steps, msg) = run(1000, lim);
    assert_eq!(st, crate::session::Status::Admitted, "{msg}");
    assert!(steps < 100_000, "{steps}");
    let (_, st, _, msg) = run(1000, 10_000);
    assert_eq!(st, crate::session::Status::Rejected);
    assert!(
        msg.starts_with("ResourceLimit") && msg.contains("in its elaboration"),
        "{msg}"
    );
    // and says where in the declaration's text the elaborator was
    assert!(
        msg.contains("in its elaboration (it was elaborating the text at "),
        "{msg}"
    );
}

/// A blank does not pay for the `let`s above it: n nested `let`s with a blank each cost steps and time in proportion to n.
#[test]
fn a_blank_does_not_pay_for_the_entries_of_its_context() {
    fn run(n: usize) -> (u64, std::time::Duration) {
        let lets: String = (1..=n)
            .map(|i| format!("  let x{i} = idn x{} in\n", i - 1))
            .collect();
        let src = format!(
            "{NAT}abbrev idn : {{A : Type 0}} → A → A\nidn a = a\n\nabbrev f : ℕ → ℕ\nf x0 =\n{lets}  x{n}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let started = super::OnCpu::start();
            let c = check_file(&src, stack);
            let f = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!(f.status, crate::session::Status::Admitted, "{:?}", f.errors);
            (f.steps.elaboration + f.steps.kernel, started.elapsed())
        })
    }
    let (few, many) = (run(8_000), run(32_000));
    assert!(
        many.0 < 5 * few.0 && many.1 < 10 * few.1,
        "[needs a calm machine] {few:?} at 8,000, {many:?} at 32,000"
    );
}

/// A declaration refused at the step limit while it is being elaborated says where in its text
/// the elaborator was: the innermost term it had entered and not yet left. Under growing limits
/// the position goes into the first line's nest, back out term by term as each is left, and on
/// to the second line's.
#[test]
fn a_step_limit_refusal_says_where_in_the_text_elaboration_was() {
    // (two nests of `elim`s, which cost steps to elaborate, one to a line)
    let nest = |n: usize| {
        let mut body = String::new();
        for k in 1..=n {
            body += &format!("elim y{} [ zero ↦ zero | suc y{k} ↦ ", k - 1);
        }
        body += &format!("y{n}");
        body += &" ]".repeat(n);
        body
    };
    let src = format!(
        "{NAT}
data Two : Type 0 where
  two : ℕ → ℕ → Two

abbrev t : ℕ → Two
t y0 =
  two ({})
      ({})
",
        nest(12),
        nest(12)
    );
    let at = |max_steps: u64| -> Option<(crate::session::Status, String)> {
        let c = crate::session::check_file_with(
            &src,
            crate::session::CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(max_steps),
            ),
        );
        let d = c.decls.iter().find(|d| d.name == "t")?;
        Some((
            d.status,
            d.errors
                .first()
                .map(|e| e.message.finding())
                .unwrap_or_default(),
        ))
    };
    // the position a refusal of `t` names, as [line, column, line, column]; `None` when `t` is
    // admitted, is refused for another reason (a limit too small for `ℕ` itself), or names none
    let t_line = src.lines().position(|l| l == "t y0 =").expect("t y0 =") + 1;
    let position = |max_steps: u64| -> Option<[usize; 4]> {
        let (status, msg) = at(max_steps)?;
        if status == crate::session::Status::Admitted {
            return None;
        }
        let rest = msg.strip_prefix("in its elaboration (it was elaborating the text at ")?;
        let n: Vec<usize> = rest
            .split([')', ';'])
            .next()?
            .split(['–', ':'])
            .map(|x| x.parse().expect("a mark's group must be a number"))
            .collect();
        Some([n[0], n[1], n[2], n[3]])
    };
    let inside = |a: &[usize; 4], b: &[usize; 4]| {
        (b[0], b[1]) <= (a[0], a[1]) && (a[2], a[3]) <= (b[2], b[3])
    };
    let (l1, l2) = (t_line + 1, t_line + 2);
    // a scan of the limits that refuse it: both lines are reached, the first before the second; and the innermost term, not just the argument
    let most = check_file(&src, antt_terms::StackBudget::UNLIMITED)
        .decls
        .last()
        .expect("t")
        .steps
        .elaboration;
    let coarse: Vec<(u64, [usize; 4])> = (10..200_000)
        .step_by(1 + most as usize / 60)
        .map_while(|n| match at(n) {
            Some((crate::session::Status::Admitted, _)) => None,
            _ => Some((n, position(n))),
        })
        .filter_map(|(n, p)| p.map(|p| (n, p)))
        .collect();
    // (before the body and after it: the signature, the clause)
    assert!(
        coarse.iter().all(|(_, p)| p[0] >= t_line - 1 && p[2] <= l2),
        "{coarse:?}"
    );
    let coarse = Vec::from_iter(coarse.into_iter().filter(|(_, p)| p[0] >= l1));
    assert!(!coarse.is_empty());
    let first_on_l2 = coarse
