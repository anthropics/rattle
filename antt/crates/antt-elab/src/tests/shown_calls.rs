// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck eliminator is DISPLAYED as the call of the function that it was compiled from (`elab/shown_calls.rs`): what a goal and a refusal then
//! read, where no call is shown, and that nothing but the text moves.

use crate::session::{
    CheckOptions, Checked, DeclReport, Fault, FaultAt, MemoryModules, Status, check_with,
    check_with_fault,
};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ i. a

abbrev ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i. f (p i)

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

app : {A : Type 0} → L A → L A → L A
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

rev : {A : Type 0} → L A → L A
unfolding app
rev nil = nil
rev (cons x xs) = app (rev xs) (cons x nil)

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

";

/// `PRE` and then `text`, checked as the module `lib.App` with holes allowed. (A text with no module's name is shown no call: so are antt's
/// built-in texts.)
fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

#[test]
fn the_index_is_the_same_where_a_functions_definitions_are_read_apart() {
    use crate::elab::shown_calls::Index;
    use antt_terms::syntax::DefId;
    let c = check(
        "half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

len : {A : Type 0} {n : ℕ} → Vec A n → ℕ
len vnil = zero
len (vcons x xs) = go (len xs)
  where
    go : ℕ → ℕ
    go zero = suc zero
    go (suc m) = suc (suc m)
",
    );
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
    let g = &c.globals;
    let (rows, none) = (g.defs().len(), std::iter::empty);
    let mut in_order = Index::default();
    in_order.extend(g, none());
    let mut the_order_told = false;
    for f in ["plus", "rev", "half", "len"] {
        let named = |name: String| g.lookup(&name).unwrap_or_else(|| panic!("{name}"));
        let promised = [format!("lib.App.{f}.@unfolding"), format!("lib.App.{f}")].map(named);
        let under = format!("lib.App.{f}.");
        let its = |d: &DefId| g.def(*d).is_some_and(|d| d.name.starts_with(&under));
        let tail = Vec::from_iter((0..rows as u32).map(DefId).filter(its));
        for a_hand_asked in [false, true] {
            let mut apart = Index::default();
            if a_hand_asked {
                apart.extend(g, tail.iter().copied());
            }
            apart.installed(rows, &tail, &promised);
            apart.extend(g, none());
            assert_eq!(apart.census(), in_order.census(), "{f} {a_hand_asked}");
        }
        let mut too_late = Index::default();
        too_late.installed(rows, &[], &promised);
        too_late.installed(rows, &tail, &[]);
        too_late.extend(g, none());
        the_order_told |= too_late.census() != in_order.census();
    }
    assert!(the_order_told);
}

/// [`check`], with no eliminator shown as a call.
fn check_with_no_call_shown(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let none = Fault {
            declaration: String::new(),
            at: FaultAt::NoCallShown,
        };
        check_with_fault(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
            none,
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The goals of `name`: each one's type, and its normal form or the note in its place.
fn goals(c: &Checked, name: &str) -> Vec<(String, String)> {
    (decl(c, name).goals.iter())
        .map(|g| {
            let shown = g.goal.as_ref().expect("a type");
            let normal = shown.normal.clone().or_else(|| g.normal_note.clone());
            (shown.glued.clone(), normal.unwrap_or_default())
        })
        .collect()
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

/// A λ among a shown call's arguments takes its variables' types from the function's declared type, so a field's implicit argument is known as one, and left out.
#[test]
fn a_lambda_in_a_shown_call_is_read_by_the_type_of_its_place() {
    let c = check(
        "record R : Type 0 where
  at : {n : ℕ} → Vec ℕ n → ℕ

abbrev fold : {A : Type 0} → (A → ℕ → ℕ) → L A → ℕ
fold f nil = zero
fold f (cons x xs) = f x (fold f xs)

abbrev sum : L R → ℕ
sum l = fold (λ r k. r.at {n = zero} vnil) l

g : (l : L R) → sum l ≡ zero
g l = ?
",
    );
    let unfolded = &goals(&c, "g")[0].1;
    assert!(unfolded.contains("(λ x hxs. x.at vnil)"), "{unfolded}");
}

/// A function by clauses into a type of paths, stuck on a variable and applied to a dimension. It is shown as its call, applied as one writes it:
/// `turns a i`.
#[test]
fn a_shown_call_that_is_a_path_is_applied_to_a_dimension_as_one_writes_it() {
    let c = check(
        "data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

turns : ℕ → base ≡ base
turns zero = λ i. base
turns (suc n) = λ i. loop i

abbrev pad : base ≡ base → base ≡ base
pad p = λ i. hcom 0 1 (p i) [ i = 0 ↦ k. base | i = 1 ↦ k. base ]

t : (a : ℕ) → pad (turns a) ≡ turns a
unfolding turns
t a = ?

-- a path of paths, applied to two dimensions in turn
still : ℕ → turns zero ≡ turns zero
unfolding turns
still zero = λ j. λ i. base
still (suc n) = λ j. λ i. base

diag : turns zero ≡ turns zero → base ≡ base
unfolding turns
diag s = λ i. hcom 0 1 (s i i) [ i = 0 ↦ k. base | i = 1 ↦ k. base ]

u : (a : ℕ) → diag (still a) ≡ turns zero
unfolding turns still diag
u a = ?
",
    );
    for (name, short) in [
        ("t", "hcom 0 1 (turns a i) ["),
        ("u", "hcom 0 1 (still a i i) ["),
    ] {
        assert_eq!(refusal(decl(&c, name)), "");
        let normal = &goals(&c, name)[0].1;
        assert!(normal.contains(short), "{name}: {normal}");
    }
}

/// The block's motive is a definition that takes the type's parameter. `f` has fired once and is stuck inside its case.
#[test]
fn a_call_that_is_stuck_inside_a_case_of_a_block_with_a_parameter_is_shown() {
    let c = check(
        "abbrev mutual
  f : (A : Type 0) → L A → ℕ
  f A nil = zero
  f A (cons a nil) = zero
  f A (cons a (cons b l)) = g A (cons b l)
  g : (A : Type 0) → L A → ℕ
  g A nil = zero
  g A (cons a l) = f A l

h : (x : ℕ) (xs : L ℕ) → f ℕ (cons x xs) ≡ zero
h x xs = ?
",
    );
    assert_eq!(goals(&c, "h")[0].0, "f ℕ (cons x xs) ≡ 0");
    assert!(decl(&c, "h").goals[0].computed.is_none());
}

/// Functions of a `mutual` block. Where several match on one type, each is a component of one elimination (matches §11, "Several functions on one
/// sort"), and the component, stuck, is shown as that function's call. One function's unfolding leaves another's call behind, so a function is
/// shown once the task has unfolded any function of its block: `ev`'s goal mentions `even` alone, so the task reads no body of `odd`. (An abstract
/// block has one seal, so a line that names one of its functions unfolds them all.) The last block has a nested pattern and no call that
/// needs the course-of-values memo, so it binds none.
#[test]
fn a_stuck_call_of_a_function_of_a_mutual_block_is_shown() {
    let c = check(
        "data Bool : Type 0 where
  true false : Bool

mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n

ev : (n : ℕ) → even (suc n) ≡ true
unfolding even
ev n = ?

mutual
  sum : ℕ → ℕ → ℕ
  sum zero a = a
  sum (suc n) a = suc (mus a n)
  mus : ℕ → ℕ → ℕ
  mus a zero = a
  mus a (suc n) = sum n (suc a)

sm : (n a : ℕ) → sum (suc n) a ≡ mus a (suc n)
unfolding sum mus
sm n a = ?

mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest

mutual
  size : Tree → ℕ
  size (node f) = suc (sizes f)
  sizes : Forest → ℕ
  sizes fnil = zero
  sizes (fcons t f) = plus (size t) (sizes f)

sz : (f : Forest) → size (node f) ≡ zero
unfolding size sizes
sz f = ?

mutual
  up : ℕ → ℕ
  up zero = zero
  up (suc zero) = suc zero
  up (suc (suc n)) = suc (up (suc n))
  down : ℕ → ℕ
  down zero = zero
  down (suc n) = up n

dn : (n : ℕ) → down (suc n) ≡ zero
unfolding down
dn n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("ev"), ["Path Bool (odd n) true"]);
    assert_eq!(normal("sm"), ["Path ℕ (suc (mus a n)) (sum n (suc a))"]);
    assert_eq!(normal("sz"), ["Path ℕ (suc (sizes f)) 0"]);
    // (patterns two constructors deep, but no call that needs the course-of-values memo, under which a stuck call is shown raw)
    assert_eq!(normal("dn"), ["Path ℕ (up n) 0"]);
}

/// A function with a call two constructors down goes through its type's course-of-values memo (matches §11.7): it is `Y.rec_below ps P F`, and its stuck call
/// is the eliminator `F` applied to what is matched on AND to the memo. That is shown as the call: with arguments after the matched one and
/// before it, at a type with a parameter, at an indexed family, at two recursive fields, and for the functions of a `mutual` block.
#[test]
fn a_stuck_call_through_the_course_of_values_memo_is_shown() {
    let c = check(
        "half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

hf : (n : ℕ) → half (suc (suc n)) ≡ zero
unfolding half
hf n = ?

add2 : ℕ → ℕ → ℕ → ℕ
add2 k zero m = m
add2 k (suc zero) m = suc m
add2 k (suc (suc n)) m = suc (add2 (suc k) n m)

ad : (k n m : ℕ) → add2 k (suc (suc n)) m ≡ zero
unfolding add2
ad k n m = ?

every2 : {A : Type 0} → L A → L A
every2 nil = nil
every2 (cons x nil) = cons x nil
every2 (cons x (cons y ys)) = cons x (every2 ys)

ev2 : (x y : ℕ) (ys : L ℕ) → every2 (cons x (cons y ys)) ≡ nil
unfolding every2
ev2 x y ys = ?

vlen2 : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen2 vnil = zero
vlen2 (vcons x vnil) = suc zero
vlen2 (vcons x (vcons y ys)) = suc (suc (vlen2 ys))

vl2 : {n : ℕ} (x y : ℕ) (ys : Vec ℕ n) → vlen2 (vcons x (vcons y ys)) ≡ zero
unfolding vlen2
vl2 x y ys = ?

data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

left2 : Tree → ℕ
left2 leaf = zero
left2 (node leaf r) = left2 r
left2 (node (node a b) r) = plus (left2 a) (left2 r)

lf : (a b r : Tree) → left2 (node (node a b) r) ≡ zero
unfolding left2
lf a b r = ?

mutual
  a0 : ℕ → ℕ
  a0 zero = zero
  a0 (suc zero) = zero
  a0 (suc (suc n)) = suc (a1 n)
  a1 : ℕ → ℕ
  a1 zero = zero
  a1 (suc n) = a0 n

b0 : (n : ℕ) → a0 (suc (suc n)) ≡ zero
unfolding a0
b0 n = ?

b1 : (n : ℕ) → a1 (suc n) ≡ zero
unfolding a0
b1 n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("hf"), ["Path ℕ (suc (half n)) 0"]);
    assert_eq!(normal("ad"), ["Path ℕ (suc (add2 (suc k) n m)) 0"]);
    assert_eq!(normal("ev2"), ["Path (L ℕ) (cons x (every2 ys)) nil"]);
    assert_eq!(normal("vl2"), ["Path ℕ (suc (suc (vlen2 ys))) 0"]);
    assert_eq!(normal("lf"), ["Path ℕ (plus (left2 a) (left2 r)) 0"]);
    assert_eq!(normal("b0"), ["Path ℕ (suc (a1 n)) 0"]);
    assert_eq!(normal("b1"), ["Path ℕ (a0 n) 0"]);
}

/// The eliminator of such a function is its call only at the memo that the eliminator itself builds. Here `hh`'s eliminator is written out by hand, `f`,
/// and applied to `n` and to a memo. (Each lemma's right side unfolds `hh`: a function that the task has not unfolded is never shown.)
#[test]
fn an_eliminator_at_another_memo_than_its_own_is_no_call() {
    let by_hand = |memo: &str| {
        "(let f : (n : ℕ) → ℕ.Below {0} (λ _. ℕ) n → ℕ = elim [ zero ↦ λ H. zero | suc k ↦ λ H. let r : ℕ.Below {0} (λ _. ℕ) (suc k) → ℕ = elim k as (λ y. ℕ.Below {0} (λ _. ℕ) (suc y) → ℕ) [ zero ↦ λ H'. zero | suc j ↦ λ H'. suc H'.1.0 ] in r H ] in f n MEMO)".replace("MEMO", memo)
    };
    let lemma = |name: &str, more: &str, memo: &str| {
        format!(
            "{name} : (n : ℕ) {more}→ {} ≡ hh (suc (suc n))\nunfolding hh\n{name} = ?\n\n",
            by_hand(memo)
        )
    };
    let c = check(&format!(
        "hh : ℕ → ℕ
hh zero = zero
hh (suc zero) = zero
hh (suc (suc n)) = suc (hh n)

abbrev Q : ℕ → Type 0
Q x = ℕ

{}{}{}{}{}",
        lemma("own", "", "(ℕ.below {0} (λ _. ℕ) f n)"),
        lemma("other-step", "", "(ℕ.below {0} (λ _. ℕ) (λ m _. m) n)"),
        lemma(
            "step-and-more",
            "",
            "(ℕ.below {0} (λ _. ℕ) (λ m H. suc (f m H)) n)"
        ),
        lemma("a-variable", "(m : ℕ.Below {0} (λ _. ℕ) n) ", "m"),
        lemma("motive-by-a-name", "", "(ℕ.below {0} Q f n)"),
    ));
    let normal = |name: &str| goals(&c, name).remove(0).1;
    let shown = "(n : ℕ) → Path ℕ (hh n) (suc (hh n))";
    assert_eq!(normal("own"), shown);
    // (`Q x` is `ℕ`, so this is the same memo)
    assert_eq!(normal("motive-by-a-name"), shown);
    for name in ["other-step", "step-and-more", "a-variable"] {
        let normal = normal(name);
        // (however a raw eliminator is printed)
        assert!(
            normal.contains("elim ") && !normal.contains("Path ℕ (hh n)"),
            "{name}: {normal}"
        );
        assert!(normal.ends_with("(suc (hh n))"), "{name}: {normal}");
    }
}

/// A function that recurses two constructors down is compiled to a step `F` and a memo of its earlier results, `ℕ.below P F n`, in which `F` stands as an eliminator with
/// nothing to eliminate yet. There it is read as it was written. The call that a stuck eliminator's closure names
/// is right only in a case that has fired. (Until this change the cases of `F` were read under their own binders, where the memo may be any value, and an inner
/// eliminator there was named `gp (suc x)`, to which it does not compute. The audit of the calls that are shown failed on each of these texts, and the goal had no normal
/// form.) A fired call brings `F` to be read when it leaves such a function's call under a projection or an eliminator.
#[test]
fn the_step_that_stands_in_a_memo_is_read_as_it_was_written() {
    let c = check(
        "abbrev gp : ℕ → ℕ × ℕ
gp zero = (zero, zero)
gp (suc zero) = (suc zero, zero)
gp (suc (suc n)) = gp n

abbrev ug : ℕ → ℕ
ug zero = zero
ug (suc n) = (gp n).1

w : (n : ℕ) → ug (suc n) ≡ zero
w n = ?

abbrev gm : ℕ → ℕ → ℕ × ℕ
gm zero m = (m, m)
gm (suc n) zero = (n, n)
gm (suc zero) (suc m) = (m, m)
gm (suc (suc n)) (suc m) = gm n m

abbrev um : ℕ → ℕ → ℕ
um zero k = zero
um (suc n) k = (gm n k).1

wm : (n k : ℕ) → um (suc n) k ≡ zero
wm n k = ?

abbrev gh : ℕ → ℕ
gh zero = zero
gh (suc zero) = zero
gh (suc (suc n)) = gh n

abbrev uh : ℕ → ℕ
uh zero = zero
uh (suc n) = elim (gh n) [ zero ↦ zero | suc k ↦ k ]

wh : (n : ℕ) → uh (suc n) ≡ zero
wh n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("w"), ["Path ℕ (gp n).1 0"]);
    // (the case splits the second argument first, so that its inner eliminator holds the memo and is not applied to it)
    assert_eq!(normal("wm"), ["Path ℕ (gm n k).1 0"]);
    // (no tuple: the call of `gh` waits under an eliminator)
    assert_eq!(normal("wh"), ["Path ℕ (uh (suc n)) 0"]);
}

/// A fired clause may leave a call of another function by cases under a projection, `ub b (suc n) = (gb b n).1`, and that call may wait on an argument of its own. Then the call
/// stays, in the computed form and in the normal form. The match cannot always name what is left of it: `gb` has fired on `tt2`, and the
/// eliminator that waits on `n` stands in a case of its outer one, handed to a memo; `gn`'s type is a name for a Π; `gv` matches on an indexed family. (They do not show
/// the raw eliminator with its memo as the computed form, some 600 characters, in part in the kernel's form, which antt does not read; nor as the normal form the outer
/// call, `ub tt2 (suc n)`, whose clause has fired.)
#[test]
fn a_call_that_a_fired_clause_left_under_a_projection_stays() {
    let c = check(
        "data B2 : Type 0 where
  tt2 : B2
  ff2 : B2

abbrev gb : B2 → ℕ → ℕ × ℕ
gb tt2 zero = (zero, zero)
gb tt2 (suc zero) = (suc zero, zero)
gb tt2 (suc (suc n)) = gb tt2 n
gb ff2 zero = (zero, zero)
gb ff2 (suc zero) = (zero, suc zero)
gb ff2 (suc (suc n)) = gb ff2 n

abbrev ub : B2 → ℕ → ℕ
ub b zero = zero
ub b (suc n) = (gb b n).1

s2 : (n : ℕ) → ub tt2 (suc n) ≡ zero
s2 n = ?

abbrev T3 : Type 0
T3 = ℕ → ℕ × ℕ

abbrev gn : T3
gn zero = (suc zero, zero)
gn (suc zero) = (suc zero, suc zero)
gn (suc (suc n)) = gn n

abbrev un : ℕ → ℕ
un zero = zero
un (suc n) = (gn n).1

n1 : (n : ℕ) → un (suc n) ≡ zero
n1 n = ?

abbrev gv : {n : ℕ} → Vec ℕ n → ℕ × ℕ
gv vnil = (zero, zero)
gv (vcons x vnil) = (x, zero)
gv (vcons x (vcons y v)) = gv v

abbrev uv : {n : ℕ} → Vec ℕ n → ℕ
uv vnil = zero
uv (vcons x v) = (gv v).1

v1 : {n : ℕ} (x : ℕ) (v : Vec ℕ n) → uv (vcons x v) ≡ zero
v1 x v = ?

abbrev f3 : B2 → ℕ → ℕ × ℕ
f3 tt2 n = ((gb tt2 (suc n)).0, zero)
f3 ff2 n = (zero, zero)

a3 : (n : ℕ) → (f3 tt2 n).0 ≡ zero
a3 n = ?

abbrev f6 : B2 → ℕ → ℕ × ℕ
f6 tt2 n = ((gb tt2 (suc n)).1, zero)
f6 ff2 n = (zero, zero)

a6 : (n : ℕ) → (f6 tt2 n).0 ≡ zero
a6 n = ?

abbrev g2 : ℕ → ℕ × ℕ
g2 zero = (zero, zero)
g2 (suc n) = (n, n)

abbrev g1 : B2 → ℕ → ℕ × ℕ
g1 tt2 n = g2 n
g1 ff2 n = (zero, zero)

abbrev u1 : ℕ → ℕ
u1 zero = zero
u1 (suc n) = (g1 tt2 n).1

b1 : (n : ℕ) → u1 (suc n) ≡ zero
b1 n = ?

abbrev gr : L (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ
gr nil p = p
gr (cons x l) p = gr l x

abbrev ur : L (ℕ × ℕ) → ℕ
ur nil = zero
ur (cons p l) = (gr l p).1

b2 : (p : ℕ × ℕ) → ur (cons p nil) ≡ zero
b2 p = ?

c1 : (n : ℕ) → (gb tt2 n).1 ≡ zero
c1 n = ?

c2 : (n : ℕ) → gb tt2 n ≡ (zero, zero)
c2 n = ?

c3 : (n : ℕ) → suc (gb tt2 n).1 ≡ zero
c3 n = ?

abbrev isz : ℕ → ℕ
isz zero = suc zero
isz (suc n) = zero

c4 : (n : ℕ) → isz (gb tt2 n).1 ≡ zero
c4 n = ?

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev T5 : ℕ → Type 0 → Type 0
T5 k A = L A

abbrev Ev : ℕ → Type 0
Ev zero = ℕ
Ev (suc zero) = ℕ
Ev (suc (suc zero)) = T5 (add zero zero) ℕ
Ev (suc (suc (suc n))) = T5 (add zero n) (Ev n)

d1 : (n : ℕ) → Ev (suc (suc (suc n)))
d1 n = ?

e1 : gb tt2 zero ≡ (zero, zero)
e1 = ?

e2 : Ev zero
e2 = ?

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

e3 : (n : ℕ) → half (suc (suc n)) ≡ zero
e3 n = ?

e4 : (k : ℕ) → k ≡ half zero
e4 k = ?

abbrev gy : ℕ → ℕ → ℕ
gy zero m = m
gy (suc zero) m = suc m
gy (suc (suc n)) m = gy n m

k1 : (m : ℕ) → gy zero m ≡ zero
k1 m = ?

abbrev Eqh : ℕ → Type 0
Eqh k = half k ≡ zero

k2 : Eqh zero
k2 = ?

k3 : (n : ℕ) → Eqh n
k3 n = ?

abbrev gp : ℕ → ℕ × ℕ → ℕ
gp zero p = p.0
gp (suc zero) p = p.1
gp (suc (suc n)) p = gp n p

k4 : (p : ℕ × ℕ) → gp zero p ≡ zero
k4 p = ?

k5 : (q : ℕ × ℕ) → gy zero q.0 ≡ zero
k5 q = ?

abbrev gd : ℕ → ℕ → ℕ
gd zero m = add m m
gd (suc zero) m = m
gd (suc (suc n)) m = gd n m

abbrev Eqd : ℕ → ℕ → Type 0
Eqd k m = gd k m ≡ zero

k6 : (m : ℕ) → Eqd zero m
k6 m = ?
",
    );
    let forms = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let shown = d.goals[0].goal.as_ref().expect("a goal");
        (d.goals[0].computed.clone(), shown.normal.clone())
    };
    let both =
        |computed: &str, normal: &str| (Some(computed.to_string()), Some(normal.to_string()));
    assert_eq!(
        forms("s2"),
        both("(gb tt2 n).1 ≡ 0", "Path ℕ (gb tt2 n).1 0")
    );
    assert_eq!(forms("n1"), both("(gn n).1 ≡ 0", "Path ℕ (gn n).1 0"));
    assert_eq!(forms("v1"), both("(gv v).1 ≡ 0", "Path ℕ (gv v).1 0"));
    // The projection on `f3 tt2 n` has fired, on the tuple that `f3` makes. The `.0` or `.1` in which the stuck value ends is another, from inside the field: no call of
    // `f3` or `f6` is kept for what stands beneath it. (The audit of the calls that are shown fails if one is.)
    for name in ["a3", "a6"] {
        let (computed, normal) = forms(name);
        let normal = normal.expect("a normal form");
        assert!(
            !normal.contains("internal error") && !normal.contains("f3") && !normal.contains("f6"),
            "{name}: {normal}"
        );
        assert!(
            !computed.is_some_and(|c| c.contains("f3") || c.contains("f6")),
            "{name}"
        );
    }
    // the last call that waits, not the first: `g1` has fired
    assert_eq!(forms("b1"), both("(g2 n).1 ≡ 0", "Path ℕ (g2 n).1 0"));
    // nothing of `gr nil p` waits: it has come to `p`
    assert_eq!(forms("b2"), both("p.1 ≡ 0", "Path ℕ p.1 0"));
    // Where such a call is the position itself, it stays: `gb` has fired on `tt2` and has come to `ℕ.rec_below …`, its own elimination under way. Nothing has computed, so
    // no computed form is said. (It is not `ℕ.rec_below (λ x. ℕ × ℕ) (elim ℕ {0} …) n`.)
    let normal_alone = |normal: &str| (None, Some(normal.to_string()));
    assert_eq!(forms("c1"), normal_alone("Path ℕ (gb tt2 n).1 0"));
    assert_eq!(forms("c2"), normal_alone("Path (ℕ × ℕ) (gb tt2 n) (0, 0)"));
    assert_eq!(forms("c3"), normal_alone("Path ℕ (suc (gb tt2 n).1) 0"));
    assert_eq!(forms("c4"), normal_alone("Path ℕ (isz (gb tt2 n).1) 0"));
    // Where the eliminator that was handed on HAS fired, what it came to is shown.
    assert_eq!(forms("d1").0.as_deref(), Some("T5 n (Ev n)"));
    // So it is where what it came to is no call: a constructor, a tuple, a type.
    assert_eq!(
        forms("e1"),
        both(
            "◌≡◌ {A = ℕ × ℕ} (0, 0) (0, 0)",
            "Path (ℕ × ℕ) (0, 0) (0, 0)"
        )
    );
    assert_eq!(forms("e2"), both("ℕ", "ℕ"));
    assert_eq!(
        forms("e3"),
        both("suc (half n) ≡ 0", "Path ℕ (suc (half n)) 0")
    );
    assert_eq!(forms("e4"), both("k ≡ 0", "Path ℕ k 0"));
    // So it is where the clause has come to a variable, and where a definition stands for a call of such a function in which a clause has fired.
    assert_eq!(forms("k1"), both("m ≡ 0", "Path ℕ m 0"));
    assert_eq!(forms("k2"), both("◌≡◌ {A = ℕ} 0 0", "Path ℕ 0 0"));
    // where nothing fires the definition stays
    assert_eq!(forms("k3"), normal_alone("Path ℕ (half n) 0"));
    // a clause that comes to a projection of a variable has fired too: no eliminator waits
    assert_eq!(forms("k4").0.as_deref(), Some("p.0 ≡ 0"));
    assert_eq!(forms("k5").0.as_deref(), Some("q.0 ≡ 0"));
    // and one that comes to a stuck call of another function, beneath a definition
    assert_eq!(forms("k6").0.as_deref(), Some("add m m ≡ 0"));
}

/// Two systems with no face are one term. A function into `(i : 𝕀) → ℕ [ ]` has such a system in its motive. (They are not compared by their `Args`, which record where an
/// empty run would start. The match would then find no call of such a function, and the audit would report the right call `dd n` as one that does not compute to its eliminator.)
#[test]
fn two_systems_with_no_face_are_one_term() {
    let c = check(
        "abbrev dd : ℕ → (i : 𝕀) → ℕ [ ]
dd zero = λ i. zero
dd (suc n) = λ i. dd n i

w : (n : ℕ) (i : 𝕀) → dd n i ≡ zero
w n i = ?

ws : (n : ℕ) (i : 𝕀) → dd (suc n) i ≡ zero
ws n i = ?

de : ℕ → (i : 𝕀) → ℕ [ ]
de zero = λ i. zero
de (suc n) = λ i. de n i

we : (n : ℕ) (i : 𝕀) → de (suc n) i ≡ zero
unfolding de
we n i = ?

vf : {n : ℕ} → Vec ℕ n → (i : 𝕀) → ℕ [ ]
vf vnil = λ i. zero
vf (vcons x xs) = λ i. vf xs i

wv : {n : ℕ} (v : Vec ℕ n) (i : 𝕀) → vf v i ≡ zero
unfolding vf
wv v i = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("w"), ["Path ℕ (dd n i) 0"]);
    assert_eq!(normal("ws"), ["Path ℕ (dd n i) 0"]);
    assert_eq!(normal("we"), ["Path ℕ (de n i) 0"]);
    // (Over an indexed family the match alone finds a call. Here every build printed the eliminator, `(elim v as (λ n' x. (i' : 𝕀) → ℕ [ ]) [ … ]) i`.)
    assert_eq!(normal("wv"), ["Path ℕ (vf v i) 0"]);
}

/// A definition of the first shape whose `let` holds any other definition, applied to more than that definition binds and last to an eliminator, is
/// passed over. (The index reads every definition of the session, so a panic there would lose every goal that holds an eliminator.)
#[test]
fn a_let_that_holds_another_definition_applied_is_passed_over() {
    let c = check(
        "abbrev pl : ℕ → ℕ → ℕ → ℕ → ℕ
pl a b c d = a

abbrev k : ℕ → ℕ
k a = a

abbrev w : ℕ → ℕ → ℕ → ℕ
w = λ a. pl a (k a)

abbrev f : ℕ → ℕ → ℕ
f = λ n. let g = w n (elim n [ zero ↦ zero | suc j ↦ j ]) in λ m. g m

hp : (n : ℕ) → plus n zero ≡ n
unfolding plus
hp n = ?
",
    );
    assert_eq!(goals(&c, "hp")[0].1, "Path ℕ (plus n 0) n");
}

/// The functions of a `mutual` block that take the data type's parameter as an argument share their cases' definitions too, closed over the
/// parameter, so antt knows them for one block: with the parameter first, with another argument or the type's index before it, over two types,
/// under a course-of-values memo, and with two parameters that the functions take in different orders. So is a single function's call (`vl`; a recursion on a value of an indexed type may not take the type's index before the
/// parameter).
#[test]
fn a_stuck_call_of_a_function_that_takes_the_types_parameter_is_shown() {
    let c = check(
        "mutual
  evens : {A : Type 0} → L A → L A
  evens nil = nil
  evens (cons x xs) = cons x (odds xs)
  odds : {A : Type 0} → L A → L A
  odds nil = nil
  odds (cons x xs) = evens xs

g1 : (x : ℕ) (xs : L ℕ) → evens (cons x xs) ≡ nil
unfolding evens
g1 x xs = ?

mutual
  cu : (A : Type 0) → L A → ℕ → ℕ
  cu A nil k = k
  cu A (cons x xs) k = co (suc k) A xs
  co : ℕ → (A : Type 0) → L A → ℕ
  co k A nil = k
  co k A (cons x xs) = cu A xs (suc k)

g2 : (x : ℕ) (xs : L ℕ) (k : ℕ) → cu ℕ (cons x xs) k ≡ zero
unfolding cu
g2 x xs k = ?

mutual
  pa : {A : Type 0} → L A → ℕ
  pa nil = zero
  pa (cons x nil) = zero
  pa (cons x (cons y ys)) = suc (pb ys)
  pb : {A : Type 0} → L A → ℕ
  pb nil = zero
  pb (cons x xs) = pa xs

g3 : (x y : ℕ) (ys : L ℕ) → pa (cons x (cons y ys)) ≡ zero
unfolding pa
g3 x y ys = ?

mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil : Forest A
    fcons : Tree A → Forest A → Forest A

mutual
  sizeT : {A : Type 0} → Tree A → ℕ
  sizeT (node a f) = suc (sizeF f)
  sizeF : {A : Type 0} → Forest A → ℕ
  sizeF fnil = zero
  sizeF (fcons t f) = sizeT t

g4 : (a : ℕ) (f : Forest ℕ) → sizeT (node a f) ≡ zero
unfolding sizeT
g4 a f = ?

mutual
  keep : {A : Type 0} {n : ℕ} → A → Vec A n → ℕ
  keep d vnil = zero
  keep d (vcons x xs) = suc (blank d xs)
  blank : {n : ℕ} {A : Type 0} → A → Vec A n → ℕ
  blank d vnil = zero
  blank d (vcons x xs) = keep d xs

g5 : {n : ℕ} (d x : ℕ) (xs : Vec ℕ n) → keep d (vcons x xs) ≡ zero
unfolding keep
g5 d x xs = ?

data P2 (A B : Type 0) : Type 0 where
  pz : P2 A B
  ps : A → B → P2 A B → P2 A B

mutual
  tf : {A B : Type 0} → P2 A B → ℕ
  tf pz = zero
  tf (ps a b r) = suc (tg r)
  tg : {B A : Type 0} → P2 A B → ℕ
  tg pz = zero
  tg (ps a b r) = tf r

g7 : (a : ℕ) (b : L ℕ) (r : P2 ℕ (L ℕ)) → tf (ps a b r) ≡ zero
unfolding tf
g7 a b r = ?

vl : (A : Type 0) {n : ℕ} → Vec A n → ℕ
vl A vnil = zero
vl A (vcons x xs) = suc (vl A xs)

g6 : {n : ℕ} (x : ℕ) (xs : Vec ℕ n) → vl ℕ (vcons x xs) ≡ zero
unfolding vl
g6 x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name).remove(0).1;
    assert_eq!(normal("g1"), "Path (L ℕ) (cons x (odds xs)) nil");
    assert_eq!(normal("g2"), "Path ℕ (co (suc k) ℕ xs) 0");
    assert_eq!(normal("g3"), "Path ℕ (suc (pb ys)) 0");
    assert_eq!(normal("g4"), "Path ℕ (suc (sizeF f)) 0");
    assert_eq!(normal("g5"), "Path ℕ (suc (blank d xs)) 0");
    assert_eq!(normal("g6"), "Path ℕ (suc (vl ℕ xs)) 0");
    assert_eq!(normal("g7"), "Path ℕ (suc (tg r)) 0");
}

/// The functions of a `mutual` block on one type share a definition, `f.@0`, a name that no text can write: the tuple of them all, under their type's memo.
/// Where no call stands for what is left of it, it is shown written out, by the surface's own `elim`. To see that, the text is checked with no call shown at all. What is shown is
/// read back: `back` states it, and it converts with the call; with a case changed, `wrong`, it does not. No other goal here shows a numbered name either.
///
/// Checked as usual, each is a call. Seen from outside its module, `g` takes `b`, which it never uses: that argument is written `y`, the variable of the goal's
/// context that has its type.
#[test]
fn an_eliminator_that_no_call_stands_for_has_its_shared_cases_written_out() {
    let text = "data P2 (A B : Type 0) : Type 0 where
  pz : P2 A B
  ps : A → B → P2 A B → P2 A B

mod _ (B : Type 0) (b : B) where
  mutual
    f : {A : Type 0} → P2 A B → ℕ → ℕ
    f pz k = k
    f (ps x y r) k = suc (g r k)
    g : {A : Type 0} → P2 A B → ℕ → ℕ
    g pz k = k
    g (ps x y r) k = f r k

out : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → f (L ℕ) nil (ps x y r) zero ≡ zero
unfolding f
out x y r = ?

out' : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → f (L ℕ) nil (ps x y r) zero ≡ suc zero
unfolding f
out' x y r = ap suc ?

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

mod _ (B : Type 0) (b : B) where
  mutual
    unfolding double
    pf : L B → ℕ → ℕ
    pf nil k = double (suc k)
    pf (cons x r) k = suc (pg r k)
    pg : L B → ℕ → ℕ
    pg nil k = k
    pg (cons x r) k = pf r (double (suc zero))

proof-first : (x : ℕ) (r : L ℕ) → pf ℕ zero (cons x r) zero ≡ zero
unfolding pf
proof-first x r = ?

proof-first' : (x : ℕ) (r : L ℕ) → pf ℕ zero (cons x r) zero ≡ suc zero
unfolding pf
proof-first' x r = ap suc ?

abbrev line : (i : 𝕀) → ℕ
line i = suc zero

mod _ (B : Type 0) (b : B) (i : 𝕀) where
  mutual
    di : L B → ℕ → ℕ
    di nil n = line i
    di (cons x r) n = suc (dj r (line i))
    dj : L B → ℕ → ℕ
    dj nil n = n
    dj (cons x r) n = di r n

a-dimension : (i : 𝕀) (x : ℕ) (r : L ℕ) → di ℕ zero i (cons x r) zero ≡ zero
unfolding di
a-dimension i x r = ?

a-dimension' : (i : 𝕀) (x : ℕ) (r : L ℕ) → di ℕ zero i (cons x r) zero ≡ suc zero
unfolding di
a-dimension' i x r = ap suc ?

data S1 : Type 0 where
  base : S1
  next : S1 → S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

mod _ (B : Type 0) (b : B) where
  hf : S1 → ℕ → ℕ
  hf base zero = zero
  hf base (suc n) = n
  hf (next c) n = suc (hf c n)
  hf (loop i) zero = zero
  hf (loop i) (suc n) = n

a-circle : (x : S1) (n : ℕ) → hf ℕ zero (next x) n ≡ zero
unfolding hf
a-circle x n = ?

a-circle' : (x : S1) (n : ℕ) → hf ℕ zero (next x) n ≡ suc zero
unfolding hf
a-circle' x n = ap suc ?

back : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → (‹shown›) ≡ g (L ℕ) nil r zero
unfolding f
back x y r = refl

wrong : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → (‹altered›) ≡ g (L ℕ) nil r zero
unfolding f
wrong x y r = refl
";
    // what the fired clause of `f` left in the type of the hole under `ap suc`; and the same with a case changed
    const SHOWN: &str = "(elim r as (λ x'. (ℕ → ℕ) × (ℕ → ℕ)) [ pz ↦ (λ k. k, λ k. k) | ps x' y' (r' → hr) ↦ (λ k. suc (hr.1 k), λ k. hr.0 k) ]).1 0";
    let altered = SHOWN.replacen("suc (hr.1 k)", "hr.1 k", 1);
    assert_ne!(altered, SHOWN);
    let text = &text
        .replace("‹shown›", SHOWN)
        .replace("‹altered›", &altered);
    let c = check(text);
    assert_eq!(goals(&c, "out")[0].1, "Path ℕ (suc (g (L ℕ) y r 0)) 0");
    assert_eq!(decl(&c, "back").status, crate::session::Status::Admitted);
    assert_eq!(decl(&c, "wrong").status, crate::session::Status::Rejected);
    // (the holes under `ap suc` have the eliminator that the fired clause left in their types as they are stated)
    let c = check_with_no_call_shown(text);
    assert!(
        goals(&c, "out'")[0].0.contains(SHOWN),
        "{}",
        goals(&c, "out'")[0].0
    );
    // (cases that take a proof first, since the block has an `unfolding` line; cases closed over a dimension; and a function on a circle,
    // whose cases' definitions stand in a motive and in faces, and are no arguments of an eliminator)
    for name in ["proof-first'", "a-dimension'", "a-circle'"] {
        let stated = &goals(&c, name)[0].0;
        assert!(
            stated.contains("(elim ") && !stated.contains(".@"),
            "{name}: {stated}"
        );
    }
    for name in ["proof-first'", "a-dimension'"] {
        assert!(goals(&c, name)[0].0.contains("(elim r as "), "{name}");
    }
}

/// After a split the normal form of a goal names the functions whose calls are stuck: one eliminator, one inside the case of another, and
/// that of an indexed family, whose cases hold a `let` for the index.
#[test]
fn a_goals_normal_form_names_the_calls_that_are_stuck() {
    let c = check(
        "pc : (n m : ℕ) → plus n m ≡ plus m n
unfolding plus
pc zero m = ?
pc (suc n) m = ?

ra : {A : Type 0} (xs ys : L A) → rev (app xs ys) ≡ app (rev ys) (rev xs)
unfolding rev app
ra nil ys = ?
ra (cons x xs) ys = ?

vapp : {A : Type 0} {n m : ℕ} → Vec A n → Vec A m → Vec A (plus n m)
unfolding plus
vapp vnil ys = ys
vapp (vcons x xs) ys = vcons x ?

vlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen vnil = zero
vlen (vcons x xs) = suc (vlen xs)

vl : {A : Type 0} {n : ℕ} (x : A) (xs : Vec A n) → vlen (vcons x xs) ≡ suc zero
unfolding vlen
vl x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(
        normal("pc"),
        [
            "Path ℕ m (plus m 0)",
            "Path ℕ (suc (plus n m)) (plus m (suc n))"
        ]
    );
    assert_eq!(
        normal("ra")[1],
        "Path (L A) (app (rev (app xs ys)) (cons x nil)) (app (rev ys) (app (rev xs) (cons x nil)))"
    );
    // (here the eliminator stood in the goal's type itself)
    assert_eq!(goals(&c, "vapp")[0].0, "Vec A (plus n' m)");
    assert_eq!(normal("vl"), ["Path ℕ (suc (vlen xs)) 1"]);
    for name in ["pc", "ra", "vapp", "vl"] {
        assert_eq!(decl(&c, name).status, Status::HasHoles, "{name}");
    }
}

/// A function is shown only if the task has unfolded it. An eliminator that is written by hand, to the letter the one that `plus` is compiled
/// to, stays as it was written: with no `unfolding` line, and under one that nothing in the declaration makes use of.
#[test]
fn a_function_that_the_task_has_not_unfolded_is_not_shown() {
    let body = "let e : ℕ → ℕ = elim n [ zero ↦ λ m. m | suc (k → h) ↦ λ m. suc (h m) ] in let g : e m ≡ zero = ? in zero";
    let c = check(&format!(
        "shut : (n m : ℕ) → ℕ
shut n m = {body}

under : (n m : ℕ) → ℕ
unfolding plus
under n m = {body}
"
    ));
    for name in ["shut", "under"] {
        assert_eq!(refusal(decl(&c, name)), "");
        let shown = &goals(&c, name)[0];
        assert!(
            shown.1.contains("(elim n as ") && !shown.1.contains("plus"),
            "{name}: {shown:?}"
        );
    }
}

/// An abstract function is shown as a call only where it equals its body. `peek` unfolds `plus` in one place alone, by `unfold … in`; the goal
/// beside that place holds `plus`'s eliminator, written by hand, and there `plus` does not unfold.
#[test]
fn an_abstract_function_is_shown_only_where_it_unfolds() {
    let c = check(
        "peek : (n m : ℕ) → ℕ
peek n m =
  let p : plus (suc n) m ≡ suc (plus n m) = unfold plus in refl in
  let e : ℕ → ℕ = elim n [ zero ↦ λ m. m | suc (k → h) ↦ λ m. suc (h m) ] in
  let g : e m ≡ zero = ? in
  zero
",
    );
    assert_eq!(refusal(decl(&c, "peek")), "");
    let shown = &goals(&c, "peek")[0];
    assert!(
        shown.1.contains("(elim n as ") && !shown.1.contains("plus n m"),
        "{shown:?}"
    );
}

/// An abstract function whose first argument is a face's proof is not read off its eliminator. Its call is shown as it stands written.
#[test]
fn an_abstract_function_that_takes_a_proof_first_keeps_its_arguments_in_place() {
    let c = check(
        "pick : [ 0 = 0 ] → {A : Type 0} → A → A → ℕ → A
pick a b n = elim n as (λ _. _) [ zero ↦ a | suc k ↦ b ]

abbrev via : ℕ → ℕ → ℕ
unfolding pick
via m n = pick m zero n

g : (m n : ℕ) → via m n ≡ zero
unfolding pick
g m n = ?
",
    );
    assert_eq!(refusal(decl(&c, "g")), "");
    let shown = &goals(&c, "g")[0];
    assert!(shown.1.contains("pick m 0 n"), "{shown:?}");
}

/// Two functions with one eliminator: each call is convertible with it. The one is shown that the declaration's own line unfolds.
#[test]
fn of_two_functions_with_one_eliminator_the_one_that_the_line_unfolds_is_shown() {
    let c = check(
        "abbrev sulp : ℕ → ℕ → ℕ
sulp m zero = m
sulp m (suc n) = suc (sulp m n)

a : (n m : ℕ) → plus (suc n) m ≡ zero
unfolding plus
a n m = ?

b : (n m : ℕ) → sulp m (suc n) ≡ zero
b n m = ?
",
    );
    assert!(
        goals(&c, "a")[0].1.contains("suc (plus n m)"),
        "{:?}",
        goals(&c, "a")
    );
    assert!(
        goals(&c, "b")[0].1.contains("suc (sulp m n)"),
        "{:?}",
        goals(&c, "b")
    );
}

/// The match finds a term for every leading argument, also for one that is no parameter of the data type and stands only beneath binders of the
/// eliminator: the element type of `rep`, the function and both types of `map`.
#[test]
fn a_leading_argument_that_is_no_parameter_of_the_data_type_is_found() {
    let c = check(
        "rep : {A : Type 0} → ℕ → A → L A
rep zero a = nil
rep (suc n) a = cons a (rep n a)

map : {A B : Type 0} → (A → B) → L A → L B
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

r : {A : Type 0} (n : ℕ) (a : A) → rep (suc n) a ≡ nil
unfolding rep
r n a = ?

m : {A B : Type 0} (f : A → B) (x : A) (xs : L A) → map f (cons x xs) ≡ nil
unfolding map
m f x xs = ?
",
    );
    assert!(
        goals(&c, "r")[0].1.contains("cons a (rep n a)"),
        "{:?}",
        goals(&c, "r")
    );
    assert!(
        goals(&c, "m")[0].1.contains("cons (f x) (map f xs)"),
        "{:?}",
        goals(&c, "m")
    );
}

/// A function whose body is a written `elim` is known again too. And where a leading argument is a function that was given as a λ, the eliminator's
/// cases hold the β-reducts: the λ is shown, made of what stands in the case.
#[test]
fn a_function_that_was_given_as_a_lambda_is_shown_as_one() {
    let c = check(
        "abbrev fold : {A B : Type 0} → (A → B → B) → B → L A → B
fold f b xs = elim xs [ nil ↦ b | cons x (xs → hxs) ↦ f x hxs ]

count : {A : Type 0} → (A → ℕ) → L A → ℕ
count w nil = zero
count w (cons x xs) = plus (w x) (count w xs)

a : (xs : L ℕ) → fold (λ x n. suc n) zero xs ≡ zero
a xs = ?

b : (k : ℕ) (x : ℕ) (xs : L ℕ) → count (λ y. plus y k) (cons x xs) ≡ zero
unfolding count
b k x xs = ?
",
    );
    assert!(
        goals(&c, "a")[0].1.contains("(λ x hxs. suc hxs) 0 xs) 0"),
        "{:?}",
        goals(&c, "a")
    );
    assert!(
        goals(&c, "b")[0].1.contains("(λ x'. plus x' k) xs)) 0"),
        "{:?}",
        goals(&c, "b")
    );
}

/// A function whose body is a written `elim` under TYPED binders is known again as well. In a body a typed binder's annotation stays in the term, as
/// `λ n. let _ : ℕ = n in …`, so the eliminator stands beneath those `let`s too, which are no binders of the function: all typed, the second
/// alone, a group whose second is eliminated. `len` never uses its second argument, which only the eliminator's closure tells: its environment holds the `let`s.
#[test]
fn a_written_elim_under_typed_binders_is_shown_as_the_call() {
    let c = check(
        "abbrev all : ℕ → ℕ → ℕ
all = λ (n : ℕ) (m : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

abbrev second : ℕ → ℕ → ℕ
second = λ n (m : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

abbrev group : ℕ → ℕ → ℕ
group = λ (m n : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

a : (n m : ℕ) → all (suc n) m ≡ zero
a n m = ?

b : (n m : ℕ) → second (suc n) m ≡ zero
b n m = ?

c : (n m : ℕ) → group m (suc n) ≡ zero
c n m = ?

abbrev len : (A : Type 0) → ℕ → L A → ℕ
len = λ (A : Type 0) (unused : ℕ) (xs : L A). elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → h) ↦ suc h ]

d : (xs : L ℕ) → len ℕ (suc zero) (cons zero xs) ≡ zero
d xs = ?
",
    );
    for (name, normal) in [
        ("a", "Path ℕ (suc (all n m)) 0"),
        ("b", "Path ℕ (suc (second n m)) 0"),
        ("c", "Path ℕ (suc (group m n)) 0"),
        ("d", "Path ℕ (suc (len ℕ 1 xs)) 0"),
    ] {
        assert_eq!(goals(&c, name)[0].1, normal, "{name}");
    }
}

/// Fourteen functions of one shape, each calling the one before. Their nest of eliminators, written out, is known again: each part is asked about once.
#[test]
fn a_nest_of_eliminators_over_one_type_is_read_as_its_call() {
    let (mut text, mut nest) = (String::new(), "n0".to_string());
    for k in 0..14 {
        let rest = match k {
            0 => "n".to_string(),
            _ => format!("h{} n", k - 1),
        };
        text += &format!("abbrev h{k} : ℕ → ℕ\nh{k} zero = zero\nh{k} (suc n) = {rest}\n\n");
        nest = format!(
            "elim n{} as (λ _. ℕ) [ zero ↦ zero | suc n{k} ↦ {nest} ]",
            k + 1
        );
    }
    text += &format!("t : (n14 : ℕ) → h13 n14 ≡ n14\nt n14 = let p : ({nest}) ≡ n14 = ? in p\n");
    assert_eq!(goals(&check(&text), "t")[0].1, "Path ℕ (h13 n14) n14");
}

/// A binder that the function applies to something else than a bound variable is told where a variable stands for it: the step of a recursion on an accessibility proof, at an indexed family,
/// with the argument alone (`r`), and before or after a bound variable (`s`, `u`).
#[test]
fn a_binder_that_is_applied_to_a_term_is_told_by_the_variable_that_stands_for_it() {
    let c = check(
        "data Acc : ℕ → Type 0 where
  acc : {x : ℕ} → ((y : ℕ) → Acc y) → Acc x

abbrev r : (k : (ℕ → ℕ) → ℕ) (n : ℕ) → Acc n → ℕ
r k n (acc h) = k (λ m. r k m (h m))

abbrev s : (k : ℕ → (ℕ → ℕ) → ℕ) (n : ℕ) → Acc n → ℕ
s k n (acc h) = k n (λ m. s k m (h m))

abbrev u : (k : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) → Acc n → ℕ
u k n (acc h) = k (λ m. u k m (h m)) n

a : (k : (ℕ → ℕ) → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → r k n (acc h) ≡ zero
a k n h = ?

b : (k : ℕ → (ℕ → ℕ) → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → s k n (acc h) ≡ zero
b k n h = ?

c : (k : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → u k n (acc h) ≡ zero
c k n h = ?
",
    );
    for (name, normal) in [
        ("a", "Path ℕ (k (λ m. r k m (h m))) 0"),
        ("b", "Path ℕ (k n (λ m. s k m (h m))) 0"),
        ("c", "Path ℕ (k (λ m. u k m (h m)) n) 0"),
    ] {
        assert_eq!(goals(&c, name)[0].1, normal, "{name}");
    }
}

/// A function that has neither shape is not known again: here the `let` holds the eliminator ALREADY APPLIED, and binders follow it. `fx a b`
/// computes to the eliminator at `a`, so the eliminator at `b` is no call of it. (The call that stands written stays.)
#[test]
fn a_let_that_holds_the_eliminator_applied_is_no_shape() {
    let c = check(
        "abbrev K : ℕ → Type 0
K n = ℕ

abbrev fx : (a : ℕ) → ℕ → K a
fx a = let g : K a = elim a as (λ x. K a) [ zero ↦ zero | suc (k → h) ↦ zero ] in λ r. g

w : (a b : ℕ) → ℕ
w a b =
  let e : K a = elim b as (λ x. K a) [ zero ↦ zero | suc (k → h) ↦ zero ] in
  let g : fx a b ≡ e = ? in
  zero
",
    );
    assert_eq!(refusal(decl(&c, "w")), "");
    assert_eq!(
        goals(&c, "w")[0].1,
        "Path ℕ (fx a b) (elim b as (λ x. K a) [ zero ↦ 0 | suc k ↦ 0 ])"
    );
}

/// A function that was declared under a `mod _` block is written inside the block without the block's variables.
#[test]
fn a_function_of_a_block_is_written_inside_the_block_by_its_bare_name() {
    let c = check(
        "mod _ (A : Type 0) where
  cat : L A → L A → L A
  cat nil ys = ys
  cat (cons x xs) ys = cons x (cat xs ys)

  c : (x : A) (xs ys : L A) → cat (cons x xs) ys ≡ nil
  unfolding cat
  c x xs ys = ?
",
    );
    let shown = &goals(&c, "c")[0].1;
    assert!(
        shown.contains("cons x (cat xs ys)") && !shown.contains("elim L"),
        "{shown}"
    );
}

/// Of a call that stands in a goal's type or in a refusal's side as it is written, and is still there when all is computed, a goal and a refusal say
/// what it waits for. Not of a call that a clause has left.
#[test]
fn a_call_that_computes_no_further_says_what_it_waits_for() {
    let c = check(
        "abbrev sulp : ℕ → ℕ → ℕ
sulp m zero = m
sulp m (suc n) = suc (sulp m n)

g : {A : Type 0} {m : ℕ} → Vec A m → Vec A (sulp zero m)
g ys = ?

r : {A : Type 0} {m : ℕ} → Vec A m → Vec A (sulp zero m)
r ys = ys

e : (m : ℕ) → sulp zero m ≡ m
e m = ?

s : (n m : ℕ) → sulp m (suc n) ≡ zero
s n m = ?

f : (k : ℕ → ℕ) (m : ℕ) → Vec ℕ (sulp zero (k m))
f k m = ?
",
    );
    let waits = "`sulp 0 m` computes no further: `sulp` matches on `m`";
    assert_eq!(
        goals(&c, "g")[0].1,
        format!("the normal form reads as the type does: {waits}")
    );
    let said = refusal(decl(&c, "r"));
    assert!(said.ends_with(&format!(" — {waits}")), "{said}");
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "e").goals[0]),
        format!("sulp 0 m ≡ m  (unfolded: Path ℕ (sulp 0 m) m)  ({waits})")
    );
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "s").goals[0]),
        "sulp m (suc n) ≡ 0  (computed: suc (sulp m n) ≡ 0)"
    );
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "f").goals[0]),
        "Vec ℕ (sulp 0 (k m))  (`sulp 0 (k m)` computes no further: `sulp` matches on `k m`)"
    );
}

/// Tactics take such a call for one: they fit the lemma to it.
#[test]
fn tactics_see_such_a_call() {
    let with = |tactic: &str| {
        check(&format!(
            "ps : (n m : ℕ) → plus n (suc m) ≡ suc (plus n m)
ps n m = ?

t : (n m : ℕ) → plus (suc n) (suc m) ≡ suc (suc (plus n m))
unfolding plus
t n m = ap suc ({tactic})
"
        ))
    };
    for tactic in ["search ps", "rw ps refl", "simp ps", "search (ps n m)"] {
        let c = with(tactic);
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{tactic}: {}",
            refusal(decl(&c, "t"))
        );
    }
}

/// The plain print beside a shown term is the print with no call shown; it has none beside it in its turn.
#[test]
fn a_refusals_terms_keep_their_plain_print() {
    let text = "ps : (n : ℕ) → plus n zero ≡ n
ps n = ?

t : (n m : ℕ) → plus (suc n) (suc m) ≡ suc (suc (plus n m))
unfolding plus
t n m = ap suc (rw ps refl)
";
    let (c, none) = (check(text), check_with_no_call_shown(text));
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains("the goal `plus n (suc m) ≡ suc (plus n m)`"),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    assert_eq!(plain, decl(&none, "t").errors[0].words());
    assert_eq!(e.message.plain().plain(), e.message.plain());
}

/// The clause on where a mismatch's two types differ as printed speaks of the prints that the sentence shows. Made of the plain prints, it quoted the
/// raw eliminators, which its reader sees nowhere. Read plainly the refusal is what it is where no call is shown.
#[test]
fn where_two_types_differ_as_printed_is_told_of_the_prints_that_the_sentence_shows() {
    // (`Fam (suc n)` has fired, and what it left in the expected type is the function's eliminator at `n`; the found type has the call `Fam n` as it is written)
    let text = |name: &str| {
        format!(
            "data {name} (A : Type 0) (k : ℕ) : Type 0 where\n  box : {name} A k\n\n\
             Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = ℕ × {name} (Fam n) zero\n\n\
             t : (n : ℕ) → {name} (Fam n) (suc zero) → Fam (suc n)\nunfolding Fam\nt n b = (zero , b)\n"
        )
    };
    // the box's name; what the refusal begins with. (Of two prints that are short as shown nothing is said: the sentence shows them whole.)
    let long = "ABoxWithAVeryLongNameThatFillsTheLineOfTheMessageAndGoesOnForSomeBytesMore";
    for (name, begins) in [
        (
            long,
            "as printed, the two types differ only where one has `0` (expected), right after `… (Fam n)`, and the other has `1` (found); computed as far as they go, ".to_string(),
        ),
        (
            "ABoxWithAName",
            "computed as far as they go, the two types are `ABoxWithAName (Fam n) 0` (expected) and `ABoxWithAName (Fam n) 1` (found): expected type `ABoxWithAName (Fam n) 0`, "
                .to_string(),
        ),
    ] {
        let c = check(&text(name));
        let e = decl(&c, "t").errors.first().expect("a refusal");
        let (shown, plain) = (e.words().into_owned(), e.plain_words());
        assert!(shown.starts_with(&begins), "{shown}");
        assert!(!shown.contains("elim "), "{shown}");
        // (the plain prints first differ at the eliminator and the call, which are one type)
        let plainly = format!(
            "as printed, the two types first differ where one has `elim n as (λ x. Type 0) [ zero ↦ ℕ | suc (n' → hn) ↦ ℕ × {name} hn 0 ]` (expected), right after `{name} (`, and the other has `Fam n` (found)"
        );
        assert!(plain.starts_with(&plainly), "{plain}");
        let none = check_with_no_call_shown(&text(name));
        assert_eq!(
            plain,
            decl(&none, "t").errors.first().expect("a refusal").words()
        );
    }
}

/// So does the clause on two VALUES that a boundary holds against each other, where the refusal is made at once.
/// `Fam (suc n)` has fired, and what it left in the boundary of the extension type is the function's eliminator at `n`; the λ's body has the call `Fam n` as it is written.
#[test]
fn where_two_values_differ_as_printed_is_told_of_the_prints_that_the_sentence_shows() {
    const LONG: &str = "aFunctionOfTwoNaturalNumbersWithAVeryLongNameThatFillsTheLineOfTheMessage";
    let text = format!(
        "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\n\
         Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ {LONG} (size (Fam n)) zero | i = 1 ↦ {LONG} (size (Fam n)) zero ]\n\n\
         t : (n : ℕ) → Fam (suc n)\nunfolding Fam\nt n = λ i. {LONG} (size (Fam n)) (suc zero)\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.starts_with("as printed, the two values differ only where one has `1` (found), right after `… (size (Fam n))`, and the other has `0` (required); computed as far as they go, "),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    // (the plain prints first differ at the call and the eliminator, which are one type)
    assert!(
        plain.starts_with("as printed, the two values first differ where one has `Fam n` (found), right after `… (size (`, and the other has `elim n as (λ x. Type 0) [ zero ↦ ℕ | "),
        "{plain}"
    );
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// And so it is at the other places that hold two values or two indices against each other: a constructor's index, the faces of a cubical subtype, and a boundary that was decided late. In
/// the last row the two are short as shown, so nothing is shown of the clause, and the plain reading keeps it.
#[test]
fn the_clause_in_front_goes_by_what_the_sentence_shows_at_every_place() {
    const LONG: &str = "aFunctionOfTwoNaturalNumbersWithAVeryLongNameThatFillsTheLineOfTheMessage";
    for (text, begins) in [
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\ndata Ix : ℕ → Type 0 where\n  mk : (n : ℕ) → Ix n\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = Ix ({LONG} (size (T n)) zero)\n\nt : (n : ℕ) → T (suc n)\nt n = mk ({LONG} (size (T n)) (suc zero))\n"
            ),
            "as printed, the two indices differ only where one has `1` (the constructor's), right after `… (size (T n))`, and the other has `0` (the expected type's); ",
        ),
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\ndata Ix : ℕ → Type 0 where\n  mk : (n : ℕ) → Ix n\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = Ix ({LONG} (size (T n)) zero)\n\nabbrev sub2 : {{m : ℕ}} → Ix m → (i : 𝕀) → (ℕ [ i = 0 ↦ m ]) → ℕ\nsub2 = λ x i k. k\n\nt : (n : ℕ) → T (suc n) → 𝕀 → ℕ\nt n x = λ i. sub2 x i ({LONG} (size (T n)) (suc zero))\n"
            ),
            "as printed, the two values differ only where one has `1` (found), right after `… (size (T n))`, and the other has `0` (required)",
        ),
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\nabbrev sel : ℕ → ℕ → ℕ → ℕ\nsel zero a b = a\nsel (suc k) a b = b\n\nabbrev Fam : ℕ → ℕ → Type 0\nFam c zero = ℕ\nFam c (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ {LONG} (size (Fam zero n)) (sel c zero (suc zero)) | i = 1 ↦ {LONG} (size (Fam zero n)) (sel c zero (suc zero)) ]\n\nabbrev K3 : {{c : ℕ}} → (n : ℕ) → Fam c (suc n) → Prim.Id ℕ c (suc zero) → ℕ\nK3 n p e = zero\n\nt : (n : ℕ) → ℕ\nt n = K3 n (λ i. {LONG} (size (Fam zero n)) zero) Prim.refl\n"
            ),
            "as printed, the two values differ only where one has `0` (found), right after `… (size (Fam 0 n))`, and the other has `(sel 1 0 1)` (required): ",
        ),
        (
            "axiom size : Type 0 → ℕ\n\naxiom g : ℕ → ℕ → ℕ\n\nabbrev Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ g (size (Fam n)) zero | i = 1 ↦ g (size (Fam n)) zero ]\n\nt : (n : ℕ) → Fam (suc n)\nt n = λ i. g (size (Fam n)) (suc zero)\n".to_string(),
            "on the face `i = 0` this λ's body is `g (size (Fam n)) 1`, but the extension (path) type requires `g (size (Fam n)) 0` there",
        ),
    ] {
        let c = check(&text);
        let e = decl(&c, "t").errors.first().expect("a refusal");
        let (shown, plain) = (e.words().into_owned(), e.plain_words());
        assert!(!shown.contains("elim "), "{shown}");
        let none = check_with_no_call_shown(&text);
        assert_eq!(
            plain,
            decl(&none, "t").errors.first().expect("a refusal").words()
        );
        assert!(shown.starts_with(begins), "{shown}");
    }
}

/// The same where the two prints are short as shown and one is over 4,096 bytes plainly, so that the plain clause is made of the further prints: nothing is
/// shown of it, and read plainly it stands before the clause on what the two compute to, as it does where no call is shown.
#[test]
fn a_clause_of_which_nothing_is_shown_keeps_its_place_in_the_plain_reading() {
    let many = vec!["ℕ"; 1_500].join(" × ");
    let text = format!(
        "data Box (A : Type 0) (k : ℕ) : Type 0 where\n  box : Box A k\n\nBig : ℕ → Type 0\nBig zero = {many}\nBig (suc n) = ℕ × Box (Big n) zero\n\n\
         t : (n : ℕ) → Box (Big n) (suc zero) → Big (suc n)\nunfolding Big\nt n b = (zero , b)\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        !shown.contains("as printed") && !shown.contains("elim "),
        "{shown}"
    );
    assert!(
        shown.contains("expected type `Box (Big n) 0`, but this has type `Box (Big n) 1`"),
        "{shown}"
    );
    assert!(
        plain.starts_with("as printed, the two types first differ where one has `elim n as "),
        "{}",
        &plain[..200]
    );
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// A comparison that had to wait for a metavariable, and is refused at the declaration's end, shows a stuck eliminator as the call that left it, as a refusal that is made at once
/// does (its two sides were the plain copies). `Fam (suc n)` has fired, and what it left in the type of `p.1` is the function's eliminator at `n`. The type
/// that `take` wants there waits for `?k`, which `x` decides. Read plainly the refusal is what it is where no call is shown.
#[test]
fn a_comparison_that_waited_shows_the_call_that_a_fired_clause_left() {
    let text = "data Box (A : Type 0) : Type 0 where\n  box : Box A\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\n\
                Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = ℕ × Box (L (Fam n))\n\n\
                W : ℕ → Type 0 → Type 0\nW zero A = A\nW (suc m) A = A\n\n\
                take : {k : ℕ} (n : ℕ) → Box (W k (Fam n)) → Q k → ℕ\ntake n a b = zero\n\n\
                t : (n : ℕ) → Fam (suc n) → Q zero → ℕ\nunfolding Fam W\nt n p x = take n p.1 x\n";
    let c = check(text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains(" ≟ ") && shown.contains("had to wait for a metavariable"),
        "{shown}"
    );
    assert!(
        shown.contains("`L (Fam n)`") && !shown.contains("elim "),
        "{shown}"
    );
    assert!(plain.contains("`L (elim n as "), "{plain}");
    let none = check_with_no_call_shown(text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// Whether the second run is made, which asks conversion where it refused ("compared part by part"), goes by the refusal's plain reading, and so does not hang on how a stuck
/// eliminator is displayed. The two types are short as written, and as shown they compute to short ones, of which the computed clause names a difference. Plainly they compute to
/// texts that agree for their first 4,096 bytes: there a session that shows no call makes the run, and so must this one.
#[test]
fn whether_conversion_is_asked_where_it_refused_goes_by_the_plain_reading() {
    let many = vec!["ℕ"; 1_500].join(" × ");
    let text = format!(
        "data Tag (k : ℕ) : Type 0 where\n  tag : Tag k\n\nBig : ℕ → Type 0\nBig zero = {many}\nBig (suc n) = ℕ × Big n\n\n\
         Pp : ℕ → ℕ → ℕ → Type 0\nPp n j k = Big (suc n) × Tag j × Tag k\n\n\
         t : (n : ℕ) → Pp n (suc zero) (suc zero) → Pp n zero (suc (suc zero))\nunfolding Pp Big\nt n b = b\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains(" — compared part by part, the two types first differ where one has "),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// One process, two sessions, the same number of definitions: the second function takes its arguments the other way round. What the first session
/// learned of its functions is not asked in the second.
#[test]
fn what_one_session_knows_of_its_functions_is_not_asked_in_another() {
    let text = |clauses: &str, call: &str| {
        format!("f : ℕ → ℕ → ℕ\n{clauses}\nq : (n m : ℕ) → {call} ≡ zero\nunfolding f\nq n m = ?\n")
    };
    let one = check(&text(
        "f zero m = m\nf (suc n) m = suc (f n m)\n",
        "f (suc n) m",
    ));
    assert!(
        goals(&one, "q")[0].1.contains("suc (f n m)"),
        "{:?}",
        goals(&one, "q")
    );
    let other = check(&text(
        "f m zero = m\nf m (suc n) = suc (f m n)\n",
        "f m (suc n)",
    ));
    assert!(
        goals(&other, "q")[0].1.contains("suc (f m n)"),
        "{:?}",
        goals(&other, "q")
    );
}

/// Over every text of the surface fixtures that is refused, reported on or has holes, each checked twice as a module: as it is, and with no eliminator shown as a call. Nothing but
/// words may differ. And the PLAIN reading of each refusal ([`crate::elab::error::ElabError::plain_words`]), by which antt holds refusals against
/// each other, is to the letter what the refusal reads where no call is shown at all: the plain copies beside the shown terms, the strings
/// that were made of parts, and the clause on what the two sides compute to.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn the_plain_reading_of_a_refusal_is_the_refusal_with_no_call_shown() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let mut files = Vec::new();
    let mut dirs: Vec<_> = ["reject", "report", "accept/holes"]
        .map(|d| root.join(d))
        .into();
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push(p);
            }
        }
    }
    files.sort();
    let audited = crate::session::SHOWN_CALLS_AUDITED
        .each_ref()
        .map(|n| n.load(std::sync::atomic::Ordering::Relaxed));
    let (mut refusals, mut shown_otherwise, mut goals_otherwise) = (0, 0, 0);
    let mut wrong: Vec<String> = Vec::new();
    for f in &files {
        let src = std::fs::read_to_string(f).expect("readable");
        let both = antt_terms::with_large_stack(move |stack| {
            let options = || CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let none = Fault {
                declaration: String::new(),
                at: FaultAt::NoCallShown,
            };
            let modules = || MemoryModules(Default::default());
            (
                check_with(&src, "lib.App", &mut modules(), options()),
                check_with_fault(&src, "lib.App", &mut modules(), options(), none),
            )
        });
        let (shown, plain) = both;
        let name = f.file_name().unwrap().to_string_lossy().to_string();
        if shown.decls.len() != plain.decls.len() {
            wrong.push(format!("{name}: another number of declarations"));
            continue;
        }
        for (s, p) in shown.decls.iter().zip(&plain.decls) {
            let figures = |d: &DeclReport| {
                let kinds: Vec<_> = d.errors.iter().map(|e| (e.kind.name(), e.span)).collect();
                format!(
                    "{} {:?} {:?} {kinds:?} {}",
                    d.name,
                    d.status,
                    d.steps,
                    d.goals.len()
                )
            };
            if figures(s) != figures(p) {
                wrong.push(format!("{name}: {} | {}", figures(s), figures(p)));
                continue;
            }
            for (e, as_it_was) in s.errors.iter().zip(&p.errors) {
                refusals += 1;
                shown_otherwise += usize::from(e.words() != as_it_was.words());
                // (the sentence on what stands by its signature is in no plain reading, nor is the clause on what a short term computes to, nor the line on a guess)
                use crate::matter::Added::{
                    AGuessWasHeldBack, LastTriesWereLeftOut, TheCallCouldNotComputeWith,
                    WhatShortTermsComputeTo,
                };
                let in_no_plain_reading = |it| {
                    matches!(
                        it,
                        &TheCallCouldNotComputeWith { .. }
                            | &WhatShortTermsComputeTo { .. }
                            | &AGuessWasHeldBack
                            | &LastTriesWereLeftOut
                    )
                };
                let as_it_was = match as_it_was.message.added().iter().any(in_no_plain_reading) {
                    true => as_it_was.plain_words().into(),
                    false => as_it_was.words(),
                };
                if e.plain_words() != as_it_was {
                    wrong.push(format!(
                        "{name}: {}:\n  plain: {}\n  with no call shown: {}",
                        s.name,
                        e.plain_words(),
                        as_it_was
                    ));
                }
            }
            goals_otherwise += (s.goals.iter().zip(&p.goals))
                .filter(|(a, b)| a.goal != b.goal)
                .count();
        }
    }
    assert!(
        wrong.is_empty(),
        "{} differ, the first:\n{}",
        wrong.len(),
        wrong[0]
    );
    // (other tests run beside this one and count too: a floor)
    if crate::session::SHOWN_CALLS_ARE_AUDITED {
        let now = crate::session::SHOWN_CALLS_AUDITED
            .each_ref()
            .map(|n| n.load(std::sync::atomic::Ordering::Relaxed));
        eprintln!(
            "the audit of shown calls, meanwhile: {} held, {} that it could not hold",
            now[0] - audited[0],
            now[1] - audited[1]
        );
        assert!(now[0] - audited[0] >= 20, "{now:?} {audited:?}");
    }
    assert!(
        files.len() > 500 && refusals > 500 && shown_otherwise >= 5 && goals_otherwise >= 1,
        "{} texts, {refusals} refusals, {shown_otherwise} of them and {goals_otherwise} goals shown otherwise: too few to mean much",
        files.len()
    );
}

/// The audit of the calls that are shown (`crate::session::audit_shown_calls`), where the build has it, holds calls against their eliminators. (The
/// count is the whole process's: tests that run beside this one add to it.)
#[test]
fn the_audit_holds_the_calls_that_are_shown() {
    use std::sync::atomic::Ordering::Relaxed;
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    let before = crate::session::SHOWN_CALLS_AUDITED[0].load(Relaxed);
    let c = check(
        "s : (n m : ℕ) → plus (suc n) m ≡ plus m (suc n)
unfolding plus
s n m = ?
",
    );
    assert!(
        goals(&c, "s")[0].1.contains("suc (plus n m)"),
        "{:?}",
        goals(&c, "s")
    );
    assert!(crate::session::SHOWN_CALLS_AUDITED[0].load(Relaxed) >= before + 2);
}

/// A λ's variable has no type in the audit, so a path at an end may stand in the eliminator where the call has its value.
#[test]
fn the_audit_spares_a_path_at_an_end_on_either_side() {
    let c = check(
        "data B : Type 0 where
  t f : B
data Pr : Type 0 where
  mk : B → B → Pr
not : B → B
not b = b
abbrev at1 : (𝕀 → B) → B
at1 l = l 1
abbrev F : ℕ → B → B → Pr
F zero y x = let w : B = not y in elim w as (λ _. Pr) [ t ↦ mk x x | f ↦ mk y w ]
F (suc n) y x = F n y x
k : Path (Path B t t → Pr) (λ x. F (suc zero) (at1 λ i. x i) (at1 λ i. x i)) (λ x. mk t f)
k = ?h
",
    );
    assert!(decl(&c, "k").notes.is_empty(), "{:?}", decl(&c, "k").notes);
}

/// Beneath `(i : 𝕀) →` a call may use `i` as a dimension: the audit binds it as one.
#[test]
fn the_audit_binds_a_dimension_as_a_dimension() {
    let c = check(
        "s : (n m : ℕ) (p : n ≡ m) (i : 𝕀) → plus (p i) m ≡ m
unfolding plus
s n m p = ?
",
    );
    assert_eq!(refusal(decl(&c, "s")), "");
    assert!(decl(&c, "s").notes.is_empty(), "{:?}", decl(&c, "s").notes);
    // (the call is read: the normal form shows it, where `plus` has been unfolded and is stuck on `p i`)
    assert!(
        goals(&c, "s")[0].1.contains("plus (p i) m"),
        "{:?}",
        goals(&c, "s")
    );
}

/// Beneath `λ e.` the audit does not know that `e` is a path from `l`: it does not hold a call whose argument applies `e` at an end.
#[test]
fn the_audit_passes_by_a_path_whose_type_it_lacks() {
    let c = check(
        "abbrev along : {A : Type 0} (F : A → Type 0) {a b : A} → a ≡ b → F a → F b
along F p u = coe 0 1 (i. F (p i)) u

abbrev len : L ℕ → ℕ
len nil = zero
len (cons x xs) = suc (len xs)

abbrev size : {n : ℕ} → Vec ℕ n → ℕ
size vnil = zero
size (vcons x v) = suc (size v)

s : (Q : (A : Type 0) → (A → ℕ) → Type 0) (l : L ℕ) (v : Vec ℕ (len l)) → Q (l ≡ nil) (λ e. size (along (λ m. Vec ℕ (len m)) e v))
s Q l v = ?
",
    );
    assert_eq!(refusal(decl(&c, "s")), "");
    assert!(c.all_caught().is_empty(), "{:?}", c.all_caught());
}

/// And it has teeth: handed `plus m n` for the eliminator that is `plus n m`, it stops the declaration with an internal error.
#[test]
fn the_audit_refuses_a_wrong_call() {
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    let src = format!(
        "{PRE}s : (n m : ℕ) → plus (suc n) m ≡ plus m (suc n)
unfolding plus
s n m = ?
"
    );
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let wrong = Fault {
            declaration: "s".to_string(),
            at: FaultAt::AWrongCallShown,
        };
        check_with_fault(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
            wrong,
        )
    });
    let said = format!("{:?} {:?}", decl(&c, "s").errors, decl(&c, "s").notes);
    assert!(
        said.contains("would be shown as a call of `lib.App.plus`"),
        "{said}"
    );
}

/// It goes into a composition, a coercion and a pair: in each of these goals the calls stand inside such a form alone.
#[test]
fn the_audit_goes_into_a_composition_a_coercion_and_a_pair() {
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    for goal in [
        "(P : ℕ → Type 0) (n m : ℕ) (j : 𝕀) → P (hcom 0 1 (plus n m) [ j = 0 ↦ _. plus n m | j = 1 ↦ _. plus n m ])",
        "(F : 𝕀 → Type 0) (g : ℕ → F 0) (P : F 1 → Type 0) (n m : ℕ) → P (coe 0 1 (i. F i) (g (plus n m)))",
        "(P : ℕ × ℕ → Type 0) (n m : ℕ) → P (plus n m, zero)",
    ] {
        let src = format!("{PRE}s : {goal}\nunfolding plus\ns = ?\n");
        let c = antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let wrong = Fault {
                declaration: "s".to_string(),
                at: FaultAt::AWrongCallShown,
            };
            check_with_fault(
                &src,
                "lib.App",
                &mut MemoryModules(Default::default()),
                options,
                wrong,
            )
        });
        let said = format!("{:?} {:?}", decl(&c, "s").errors, decl(&c, "s").notes);
        assert!(
            said.contains("would be shown as a call of `lib.App.plus`"),
            "{goal}: {said}"
        );
    }
}

/// What stands under a face that holds a cofibration variable is passed by. Evaluated without the face, the partial element `g α *` meets no clause that
/// holds, and the audit would stop a declaration whose calls are all true.
#[test]
fn the_audit_passes_by_what_stands_under_a_cofibration_variable() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev g : (α : 𝔽) → [ α ] → ℕ
g α = [ α ↦ zero ]

s : (P : B → Type 0) (α : 𝔽) (n : ℕ) → P (hcom 0 1 (le (suc zero) n) [ α ↦ _. le (suc (g α)) n ])
s P α n = ?
"
    ));
    assert!(
        decl(&c, "s").errors.is_empty(),
        "{:?}",
        decl(&c, "s").errors
    );
}

/// The clause of a refusal on what its two sides compute to, without the clauses before it and the sentence after it.
fn computed_clause(words: &str) -> &str {
    let from = words
        .find("computed as far as they go, ")
        .expect("the clause");
    let rest = &words[from..];
    // (it ends at the first ": " outside backticks)
    let mut quoted = false;
    let end = rest.char_indices().find(|(i, c)| {
        quoted ^= *c == '`';
        !quoted && *c == ':' && rest[i + 1..].starts_with(' ')
    });
    &rest[..end.expect("the refusal's own sentence").0]
}

/// An operator by clauses, and a tree to ask a variable `e` about.
const OPERATOR: &str = "\
data 𝔹 : Type 0 where
  ff : 𝔹
  tt : 𝔹

data T : Type 0 where
  lf : ℕ → T
  nd : T → T → T

infixr 6 ◌&&◌
abbrev ◌&&◌ : 𝔹 → 𝔹 → 𝔹
ff && b = ff
tt && b = b

";

/// The clause on what the two sides of `t`'s refusal compute to, where `t` follows `before`. On the way: the refusal's plain reading is what it
/// reads where no call is shown at all.
fn the_clause_of(before: &str, t: &str) -> String {
    let src = format!("{PRE}{before}{t}");
    let (shown, plain) = antt_terms::with_large_stack(move |stack| {
        let options = || CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let none = Fault {
            declaration: String::new(),
            at: FaultAt::NoCallShown,
        };
        let modules = || MemoryModules(Default::default());
        (
            check_with(&src, "lib.App", &mut modules(), options()),
            check_with_fault(&src, "lib.App", &mut modules(), options(), none),
        )
    });
    let (e, as_it_was) = (&decl(&shown, "t").errors[0], &decl(&plain, "t").errors[0]);
    assert_eq!(e.plain_words(), as_it_was.words());
    computed_clause(&e.words()).to_string()
}

/// Shown as a call, a stuck operator has its first operand before it. So the texts `e (lf a) && e (lf b)` and `e (nd (lf a) (lf b))` agree up to
/// `e (`, past the place where the terms part. Read by their operators (`report::differ`) they differ only in the two whole sides of the `≡`, which
/// is also the one pair that the terms give. The halves show the call, also where one is too long, with no call shown, to go out as data.
#[test]
fn where_two_sides_first_differ_is_not_read_off_an_operators_first_operand() {
    for n in [30, 70] {
        let (a, b) = ("a".repeat(n), "b".repeat(n));
        assert_eq!(
            the_clause_of(
                OPERATOR,
                &format!(
                    "t : (e : T → 𝔹) ({a} {b} : ℕ) → e (nd (lf {a}) (lf {b})) ≡ e (lf {a}) && e (lf {b})\nt e {a} {b} = refl\n"
                )
            ),
            format!(
                "computed as far as they go, the two types differ only where one has `e (lf {a}) && e (lf {b})` (expected) and the other has `e (nd (lf {a}) (lf {b}))` (found)"
            )
        );
    }
}

/// The arguments of a shown call can come from the stuck eliminator's own arguments, which are printed as they were written. So `f Nat' n x`
/// and `f ℕ n y` first differ, as texts, at `Nat'` and `ℕ`, which are one type. The terms differ in `x` and `y` alone.
#[test]
fn where_two_sides_first_differ_is_not_read_off_an_argument_that_is_printed_as_written() {
    let (x, y) = ("x".repeat(56), "y".repeat(56));
    assert_eq!(
        the_clause_of(
            "data Id {A : Type 0} (x : A) : A → Type 0 where\n  rfl : Id x x\n\nabbrev Nat' : Type 0\nNat' = ℕ\n\nmod _ (A : Type 0) where\n  abbrev f : ℕ → A → A\n  f zero a = a\n  f (suc n) a = f n a\n\n",
            &format!("t : (n {x} {y} : ℕ) → Id (f Nat' n {x}) (f ℕ n {y})\nt n {x} {y} = rfl\n")
        ),
        format!(
            "computed as far as they go, the two indices differ only where one has `{x}` (the constructor's) and the other has `{y}` (the expected type's)"
        )
    );
}

/// Where the terms give no pair, here because it mentions `k`, which is bound above it, the clause is made of the shown texts, which are read by their
/// operators: the one body has `&&` and the other has none, so the two bodies are what differs (`report::differ`). By brackets
/// alone they first differ at `lf k`, inside the operator's first operand, and the clause would be the plain one, with a raw eliminator.
#[test]
fn where_the_terms_give_no_pair_the_shown_texts_are_read_by_their_operators() {
    let b = "b".repeat(60);
    let clause = the_clause_of(
        OPERATOR,
        &format!(
            "t : (P : (ℕ → 𝔹) → Type 0) (e : T → 𝔹) ({b} : ℕ) → P (λ k. e (nd (lf k) (lf {b}))) → P (λ k. e (lf k) && e (lf {b}))\nt P e {b} p = p\n"
        ),
    );
    assert_eq!(
        clause,
        format!(
            "computed as far as they go, the two types differ only where one has `e (lf k) && e (lf {b})` (expected) and the other has `e (nd (lf k) (lf {b}))` (found), both beneath the binder `k`"
        )
    );
}

/// Where the terms look unlike in several ways there is no one pair, and the first of them is not told: it might be a harmless one.
/// Here the sides differ in two arguments after a nest of stuck calls, which is longer than a text may be with no call
/// shown and short with calls shown. So the plain texts are alike as far as they are read. The shown ones first differ at `e (lf a) && e (lf b)` and
/// `e (nd (lf a) (lf b))`, but "first differ" is taken from them only if the plain texts first differ too. So the clause is the plain one.
#[test]
fn the_first_of_several_pairs_is_not_told() {
    let nest = (0..70).fold("n".to_string(), |nest, _| format!("(plus {nest} zero)"));
    assert_eq!(
        the_clause_of(
            OPERATOR,
            &format!(
                "t : (P : ℕ → 𝔹 → ℕ → Type 0) (e : T → 𝔹) (n a b y z : ℕ) → P {nest} (e (nd (lf a) (lf b))) y → P {nest} (e (lf a) && e (lf b)) z\nunfolding plus\nt P e n a b y z p = p\n"
            )
        ),
        "computed as far as they go, the first 4096 bytes of the two types are identical"
    );
}

/// For the tests below: a function that matches on two arguments.
const TWO_ARGUMENTS: &str = "data B : Type 0 where
  yes : B
  no : B

data T : B → Type 0 where
  tt : T yes

abbrev le : ℕ → ℕ → B
le zero m = yes
le (suc n) zero = no
le (suc n) (suc m) = le n m

";

/// `le (suc n) m` fires on its first argument and then waits on `m`. What is left is an eliminator from inside `le`, which is no function's own. The
/// call is the same value, and it stands written in the type: it is shown, and what it is stuck on is said.
#[test]
fn a_call_that_has_fired_on_one_argument_and_waits_on_another_stays_the_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}g : (n m : ℕ) → T (le (suc n) m)
g n m = ?

r : (n m : ℕ) → T (le (suc n) m)
r n m = tt

-- a definition that only stands for the call is opened, and the call stays
abbrev under : ℕ → ℕ → B
under m n = le (suc n) m

w : (n m : ℕ) → T (under m n)
w n m = ?

-- under a function by cases that waits on the call
abbrev Is : B → Type 0
Is yes = ℕ
Is no = L ℕ

i : (n m : ℕ) → Is (le (suc n) m)
i n m = ?

-- the constructor that has been matched is shown, whatever was written for it
abbrev same : ℕ → ℕ
same n = n

a : (n m : ℕ) → T (le (same (suc n)) m)
a n m = ?
"
    ));
    assert_eq!(
        goals(&c, "g"),
        [(
            "T (le (suc n) m)".to_string(),
            "the normal form reads as the type does: `le (suc n) m` is stuck on `m`".to_string()
        )]
    );
    let said = refusal(decl(&c, "r"));
    assert!(!said.contains("elim "), "{said}");
    assert_eq!(
        goals(&c, "w"),
        [("T (under m n)".to_string(), "T (le (suc n) m)".to_string())]
    );
    assert_eq!(
        goals(&c, "i")[0].1,
        "the normal form reads as the type does: `le (suc n) m` is stuck on `m`"
    );
    assert_eq!(goals(&c, "a")[0].1, "T (le (suc n) m)");
}

/// What such a call is stuck on is read off the stuck value. It is not said that the function matches on it: what waits may have come in with an
/// argument, or be what a fired clause has left.
#[test]
fn what_a_written_call_is_stuck_on_is_read_off_the_stuck_value() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev le3 : ℕ → ℕ → ℕ → B
le3 zero a b = yes
le3 (suc n) a zero = no
le3 (suc n) a (suc b) = le3 n a b

g : (n : ℕ) (p : ℕ × ℕ) → T (le3 (suc n) p.0 p.1)
g n p = ?

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc k) = k

-- `le3` waits on `pred m`, which waits on `m`
h : (n m : ℕ) → T (le3 (suc n) m (pred m))
h n m = ?

-- the match that waits is the argument's
abbrev hand : ℕ → (ℕ → B) → ℕ → B
hand zero f m = yes
hand (suc n) f m = f m

j : (n m : ℕ) → T (hand (suc n) (λ x. elim x [ zero ↦ yes | suc k ↦ no ]) m)
j n m = ?

-- a clause has fired, and the call that it left is shown
k : (n m : ℕ) → T (le (suc (suc n)) (suc m))
k n m = ?
"
    ));
    assert_eq!(
        goals(&c, "g")[0].1,
        "the normal form reads as the type does: `le3 (suc n) p.0 p.1` is stuck on `p.1`"
    );
    assert_eq!(
        goals(&c, "h")[0].1,
        "the normal form reads as the type does: `pred m` is stuck on `m`"
    );
    assert!(
        !goals(&c, "j")[0].1.contains("matches on"),
        "{:?}",
        goals(&c, "j")
    );
    assert_eq!(goals(&c, "k")[0].1, "T (le (suc n) m)");
}

/// Such a call stays under a dimension and in a face too: the ends of a path.
#[test]
fn a_written_call_stays_in_the_ends_of_a_path() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}g : (n m : ℕ) → le (suc n) m ≡ le (suc n) m
g n m = ?
"
    ));
    assert_eq!(goals(&c, "g")[0].1, "Path B (le (suc n) m) (le (suc n) m)");
}

/// A nest of such calls, each in an argument that the one around it does not match on, is read once at each level: sixteen deep it is still
/// within the display's steps.
#[test]
fn a_nest_of_written_calls_is_read_once_at_each_level() {
    let nest = (0..16).fold("yes".to_string(), |d, _| format!("(pick (suc n) i {d})"));
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev pick : ℕ → ℕ → B → B
pick zero i d = d
pick (suc n) zero d = d
pick (suc n) (suc i) d = pick n i d

g : (n i : ℕ) → T {nest}
g n i = ?
"
    ));
    assert_eq!(
        goals(&c, "g")[0].1,
        "the normal form reads as the type does: `pick (suc n) i yes` is stuck on `i`"
    );
}

/// A call that has fired on one argument and waits on another stays the call over a `mutual` block of data types too, whose eliminators the surface
/// cannot write.
#[test]
fn so_does_one_that_waits_on_a_value_of_a_mutual_block_of_data_types() {
    let c = check(
        "data B : Type 0 where
  yes : B
  no : B

data T : B → Type 0 where
  tt : T yes

mutual
  data Val : Type 0 where
    unit : Val
    many : Vals → Val

  data Vals : Type 0 where
    none : Vals
    more : Val → Vals → Vals

abbrev fits : ℕ → Val → B
fits zero unit = yes
fits zero (many vs) = no
fits (suc n) unit = no
fits (suc n) (many vs) = yes

g : (v : Val) → T (fits zero v)
g v = ?

r : (v : Val) → T (fits zero v)
r v = tt
",
    );
    assert_eq!(
        goals(&c, "g"),
        [(
            "T (fits 0 v)".to_string(),
            "the normal form reads as the type does: `fits 0 v` is stuck on `v`".to_string()
        )]
    );
    let said = refusal(decl(&c, "r"));
    assert!(said.contains("`fits 0 v`"), "{said}");
    assert!(!said.contains("elim "), "{said}");
}

/// A function of a `mod _` block that never uses one of the block's parameters: nothing in its eliminator tells what the call had there. The call as it
/// stands written has it.
#[test]
fn a_written_call_keeps_an_argument_that_the_function_never_uses() {
    let c = check(
        "mod _ (A : Type 0) (a : A) where
  abbrev twice : ℕ → ℕ
  twice zero = zero
  twice (suc n) = suc (suc (twice n))

g : (P : ℕ → Type 0) (n : ℕ) → P (twice ℕ zero n)
g P n = ?
",
    );
    assert_eq!(
        goals(&c, "g"),
        [(
            "P (twice ℕ 0 n)".to_string(),
            "the normal form reads as the type does: `twice ℕ 0 n` is stuck on `n`".to_string()
        )]
    );
}

/// The one pair in which a refusal's two sides differ is told with such a call too.
#[test]
fn a_half_of_the_one_unlike_pair_is_shown_as_the_written_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}data Cell : B → Type 0 where
  cell : (b : B) → Cell b

idc : (b : B) → Cell b → Cell b
idc b c = c

data Box : Type 0 where
  box : (b : B) → Cell b → Box

data Holds : Box → Type 0 where
  holds : (x : Box) → Holds x

lem : (n m : ℕ) → Holds (box _ (idc _ (idc _ (idc _ (cell (le (suc n) m))))))
lem n m = holds _

r : (n m : ℕ) (b : B) → Holds (box _ (idc _ (idc _ (idc _ (cell b)))))
r n m b = lem n m
"
    ));
    let said = refusal(decl(&c, "r"));
    // (the two texts are long enough for the clause to say where they differ, and not to quote them whole)
    assert!(
        said.contains("differ only where one has `b` (expected) and the other has `le (suc n) m` (found), in 5 places"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
}

/// Two sides that differ in two places have no one pair, and where their shown texts first differ is not believed if the plain texts do not first differ
/// there. The clause made of the plain texts would write every eliminator out. The two shown texts are quoted instead.
#[test]
fn two_sides_with_no_one_pair_are_quoted_as_they_are_shown() {
    let c = check(
        "abbrev get : {A : Type 0} → L A → ℕ → A → A
get nil i d = d
get (cons x xs) zero d = x
get (cons x xs) (suc i) d = get xs i d

abbrev map : {A C : Type 0} → (A → C) → L A → L C
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

entry : ℕ × ℕ → ℕ × ℕ
entry e = (dbl e.0, e.1)

abbrev spot : L (ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ
spot E i = ((get E i (zero, zero)).0, (get E i (zero, zero)).1, zero)

abbrev erase : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
erase s = (dbl s.0, s.1, s.2)

r : (P : ℕ × ℕ × ℕ → Type 0) (E : L (ℕ × ℕ)) (i : ℕ) → P (spot (map entry E) i) → P (erase (spot E i))
r P E i p = p

-- the same with longer names
long : (P : ℕ × ℕ × ℕ → Type 0) (the-frame-of-the-function-that-is-being-run : L (ℕ × ℕ)) (the-index-of-the-local-in-that-frame : ℕ)
  → P (spot (map entry the-frame-of-the-function-that-is-being-run) the-index-of-the-local-in-that-frame)
  → P (erase (spot the-frame-of-the-function-that-is-being-run the-index-of-the-local-in-that-frame))
long P the-frame-of-the-function-that-is-being-run the-index-of-the-local-in-that-frame p = p
",
    );
    let said = refusal(decl(&c, "r"));
    assert!(
        said.contains("computed as far as they go, the two types are `P (dbl (get E i (0, 0)).0, (get E i (0, 0)).1, 0)` (expected) and `P ((get (map entry E) i (0, 0)).0, (get (map entry E) i (0, 0)).1, 0)` (found)"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
    // (longer sides are told from where both readings first differ, and lose their middles)
    let said = refusal(decl(&c, "long"));
    assert!(
        said.contains("computed as far as they go, the two types differ only where one has `dbl (get the-frame-of-the-function-that-is-being-run ")
            && said.contains(" bytes]…"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
}

/// An argument of a shown call that is not stuck itself is shown as it was written, so one value can read in two ways. Where the two shown texts first
/// differ is therefore not told of sides that show such a call: here it would be `same` against `1`, which are equal.
#[test]
fn where_two_sides_first_differ_is_not_read_off_the_arguments_of_a_written_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev same : ℕ → ℕ
same n = n

abbrev lek : ℕ → ℕ → ℕ → B
lek k zero m = yes
lek k (suc n) zero = no
lek k (suc n) (suc m) = lek k n m

abbrev one-way : ℕ → ℕ → B
one-way a b = lek (same (suc zero)) (suc a) b

abbrev another-way : ℕ → ℕ → B
another-way a b = lek (suc zero) (suc a) b

r : (P : B → ℕ → Type 0) (a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third : ℕ)
  → P (one-way a-long-name-for-the-first a-long-name-for-the-second) a-long-name-for-the-second
  → P (another-way a-long-name-for-the-first a-long-name-for-the-third) a-long-name-for-the-third
r P a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third p = p
"
    ));
    let said = refusal(decl(&c, "r"));
    let computed = said
        .split("computed as far as they go")
        .nth(1)
        .expect("the clause");
    let clause = computed.split(": expected type").next().expect("its end");
    assert!(
        clause.contains("`a-long-name-for-the-third` (expected) and the other has `a-long-name-for-the-second` (found)"),
        "{said}"
    );
}

/// A half of the one unlike pair stands in two places, one of them beneath a λ of the side. What the call has come to no longer mentions the λ's variable,
/// but the call as written does: it is not shown for the half, which would name a variable that nothing binds.
#[test]
fn a_half_is_not_shown_as_a_written_call_that_names_a_binder_of_the_side() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev fz : ℕ → ℕ → B
fz zero m = yes
fz (suc n) zero = no
fz (suc n) (suc m) = yes

r : (Q : (ℕ → B) → B → Type 0) (a-long-name-for-the-first a-long-name-for-the-second : ℕ) (a-long-name-for-the-third : B)
  → Q (λ z. fz (suc z) a-long-name-for-the-second) (fz (suc a-long-name-for-the-first) a-long-name-for-the-second)
  → Q (λ z. a-long-name-for-the-third) a-long-name-for-the-third
r Q a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third p = p
"
    ));
    let said = refusal(decl(&c, "r"));
    assert!(said.contains("in 2 places"), "{said}");
    assert!(!said.contains("fz (suc x"), "{said}");
}

/// The functions of a `mutual` block have definitions for their cases that are closed over what each case needs. So a parameter of the `mod _` block that
/// they never use stands in no closure, and nothing in the eliminator tells it. Where nothing can be chosen for it, a `_` would be decided by nothing. So the
/// eliminator is shown, which is read back.
#[test]
fn where_nothing_stands_for_an_argument_the_eliminator_is_shown() {
    let c = check(
        "mod _ {A : Type 0} (a : A) where
  mutual
    one : L ℕ → ℕ
    one nil = zero
    one (cons x xs) = suc (two xs)
    two : L ℕ → ℕ
    two nil = zero
    two (cons x xs) = one xs

i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs))
unfolding one
i P x xs = ?

back : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs)) → P (one zero (cons x xs))
unfolding one
back P x xs p = let h : P (suc (elim xs as (λ x'. ℕ × ℕ) [ nil ↦ (0, 0) | cons x' (xs' → hxs) ↦ (suc hxs.1, hxs.0) ]).1) = p in h
",
    );
    assert_eq!(goals(&c, "i")[0].1, format!("P (suc {}.1)", both("x'")));
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// An instance argument is left to the look-up.
#[test]
fn an_instance_argument_that_nothing_tells_keeps_the_call() {
    let c = check(&format!(
        "record K : Type 0 where
  n : ℕ

instance kk : K
kk = record {{ n = zero }}

{}i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one (cons x xs))
unfolding one
i P x xs = ?
",
        one_and_two("⦃k : K⦄", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two xs))");
}

/// The eliminator of `one` and `two` at `xs`, as it is shown with `x` for its binders.
fn both(x: &str) -> String {
    format!(
        "(elim xs as (λ {x}. ℕ × ℕ) [ nil ↦ (0, 0) | cons {x} (xs' → hxs) ↦ (suc hxs.1, hxs.0) ])"
    )
}

/// Two functions of a `mutual` block, under the block's header `block`. Neither uses a parameter of the block, but for what `at_nil` names.
fn one_and_two(block: &str, at_nil: &str) -> String {
    format!(
        "mod _ {block} where
  mutual
    one : L ℕ → ℕ
    one nil = {at_nil}
    one (cons x xs) = suc (two xs)
    two : L ℕ → ℕ
    two nil = {at_nil}
    two (cons x xs) = one xs

"
    )
}

/// An argument that nothing tells is one that the function never uses, so anything of its type gives the same value. Where no type mentions it either, a `_`
/// there is decided by nothing, and the goal cannot be pasted. So it is written as the outermost variable of the goal's context that has its declared type:
/// in the normal form, and in what a type as stated computes to. What is shown so is admitted.
#[test]
fn an_argument_that_nothing_tells_is_a_variable_of_the_context_that_has_its_type() {
    let c = check(&format!(
        "{}i : (P : ℕ → Type 0) (x y : ℕ) (xs : L ℕ) → P (one zero (cons y xs))
unfolding one
i P x y xs = ?

stated : (x : ℕ) (xs : L ℕ) → one zero (cons x xs) ≡ suc zero
unfolding one
stated x xs = ap suc ?

back : (P : ℕ → Type 0) (x y : ℕ) (xs : L ℕ) → P (suc (two x xs)) → P (one zero (cons y xs))
unfolding one
back P x y xs p = p
",
        one_and_two("(k : ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two x xs))");
    assert_eq!(goals(&c, "stated")[0].0, "two x xs ≡ 0");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// So too in what the two sides of a refusal compute to, among the variables that the sides name as they are quoted: `y` has the type too and stands further out, but
/// neither side names it. Where they name none of the type, the eliminator is shown.
#[test]
fn in_a_refusal_it_is_a_variable_that_the_quoted_sides_name() {
    let c = check(&format!(
        "data K : Type 0 where
  k0 : ℕ → K

data V : ℕ → Type 0 where
  v : (n : ℕ) → V n

{}named : (y u : K) (x : ℕ) (xs : L ℕ) → V (one u (cons x xs))
unfolding one
named y u x xs = v (one u xs)

none : (y : K) (x : ℕ) (xs : L ℕ) → V (one (k0 x) (cons x xs))
unfolding one
none y x xs = v (one (k0 x) xs)
",
        one_and_two("(k : K)", "zero")
    ));
    // (`k0` has a field, so nothing closed stands in)
    let raw = both("x'");
    for (name, one, two) in [
        ("named", "one u xs".to_string(), "(two u xs)".to_string()),
        ("none", format!("{raw}.0"), format!("{raw}.1")),
    ] {
        let said = decl(&c, name).errors[0].message.to_string();
        let computed = format!("`{one}` (the constructor's) and `suc {two}`");
        assert!(said.contains(&computed), "{said}");
    }
}

/// The argument that a function never uses can be a variable that the shown type itself binds, and uses nowhere else. Its binder then has a name.
#[test]
fn a_binder_that_only_a_shown_call_mentions_has_a_name() {
    let c = check(
        "abbrev All : ℕ → L ℕ → Type 0
All k nil = ℕ
All k (cons x xs) = ℕ × All k xs

abbrev G : L ℕ → Type 0
G xs = (k : ℕ) → All k (cons zero xs)

abbrev G2 : L ℕ → Type 0
G2 xs = (k : ℕ) × All k (cons zero xs)

g : (xs : L ℕ) → G xs
g xs = ?

g2 : (xs : L ℕ) → G2 xs
g2 xs = ?
",
    );
    assert_eq!(goals(&c, "g")[0].1, "(k : ℕ) → ℕ × All k xs");
    assert_eq!(goals(&c, "g2")[0].1, "(x : ℕ) × (ℕ × All x xs)");
}

/// Where no variable has the type `A → A` of such an argument, the identity stands for it.
#[test]
fn an_argument_that_nothing_tells_is_the_identity_where_no_variable_fits() {
    let c = check(&format!(
        "{}i : (P : ℕ → Type 0) (y : ℕ) (xs : L ℕ) → P (one suc (cons y xs))
unfolding one
i P y xs = ?

back : (P : ℕ → Type 0) (y : ℕ) (xs : L ℕ) → P (suc (two (λ x. x) xs)) → P (one suc (cons y xs))
unfolding one
back P y xs p = p
",
        one_and_two("(k : ℕ → ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two (λ x. x) xs))");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// Where no variable fits, a field of a variable stands there, its type read at the record's parameters and earlier fields; failing that, a constructor with no field.
#[test]
fn an_argument_that_nothing_tells_is_a_field_or_a_constructor_where_no_variable_fits() {
    for (block, given, shown) in [
        ("(m : ℕ) (w : W m)", "n (mk n)", "n s.at_n"),
        ("(m : ℕ) (w : W (suc m))", "n (mk (suc n))", ""),
        ("(f : (n : ℕ) → W n → W n)", "(λ n x. x)", ""),
        ("(k : K)", "k1", "k0"),
        ("(k : L K)", "(cons k1 nil)", "nil"),
    ] {
        let shown = match shown {
            "" => format!("{}.1", both("x")),
            chosen => format!("(two {chosen} xs)"),
        };
        let c = check(&format!(
            "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

data K : Type 0 where
  k0 k1 : K

record S (a : ℕ) : Type 0 where
  b : ℕ
  at_b : W b
  at_n : W a
  implicit : {{n : ℕ}} → W n → W n

{}i : (P : ℕ → Type 0) (n : ℕ) (s : S n) (xs : L ℕ) → P (one {given} (cons n xs))
unfolding one
i P n s xs = ?

back : (P : ℕ → Type 0) (n : ℕ) (s : S n) (xs : L ℕ) → P (one {given} (cons n xs))
unfolding one
back P n s xs = let h : P (suc {shown}) = ? in h
",
            one_and_two(block, "zero")
        ));
        assert_eq!(goals(&c, "i")[0].1, format!("P (suc {shown})"));
        let back = decl(&c, "back");
        assert!(back.errors.is_empty(), "{shown}");
    }
}

/// A closed term needs no variable.
#[test]
fn a_closed_term_stands_for_an_argument_where_the_goal_has_no_variable() {
    for (block, given, shown) in [
        ("(k : ℕ)", "(suc zero)", "0"),
        ("(k : ℕ → ℕ)", "suc", "(λ x. x)"),
    ] {
        let c = check(&format!(
            "data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n

xs : L ℕ
xs = nil

{}i : Q (one {given} (cons zero xs))
unfolding one
i = ?h
",
            one_and_two(block, "zero")
        ));
        assert_eq!(goals(&c, "i")[0].1, format!("Q (suc (two {shown} xs))"));
    }
}

/// A field that is private to another module is not taken.
#[test]
fn what_is_private_to_another_module_does_not_stand_for_an_argument() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
        pub data W : Type 0 where\n  mk : ℕ → W\n\npub record S : Type 0 where\n  hid : W\n  pub n : ℕ\n";
    let text = format!(
        "from Low use ℕ, zero, suc, L, nil, cons, W, mk, S

{}i : (P : ℕ → Type 0) (s : S) (xs : L ℕ) → P (one (mk zero) (cons zero xs))
unfolding one
i P s xs = ?
",
        one_and_two("(w : W)", "zero")
    );
    let c = super::modules::run_as(&[("Low", low)], "Top", &text);
    assert_eq!(goals(&c, "i")[0].1, format!("P (suc {}.1)", both("x")));
}

/// Where the type of one such argument mentions another, the two are chosen together: `v : W m` brings `m`, though `n` stands further out.
#[test]
fn two_arguments_that_nothing_tells_are_chosen_together() {
    let c = check(&format!(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

{}i : (P : ℕ → Type 0) (n m : ℕ) (v : W m) (x : ℕ) (xs : L ℕ) → P (one m v (cons x xs))
unfolding one
i P n m v x xs = ?

none : (P : ℕ → Type 0) (n : ℕ) (x : ℕ) (xs : L ℕ) → P (one zero (mk zero) (cons x xs))
unfolding one
none P n x xs = ?
",
        one_and_two("(a : ℕ) (w : W a)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two m v xs))");
    // (no variable is a `W` of anything)
    assert_eq!(goals(&c, "none")[0].1, format!("P (suc {}.1)", both("x'")));
}

/// An argument that nothing tells, but that the type of a told argument mentions, stays a blank: that type decides it when the text is read, and any other choice
/// would be ill typed. Here `a : ℕ` stands further out than `b`, and `p` is at `b`. (In the type as stated, which is printed from a term: in a normal form the
/// eliminator's closure tells `b`.)
#[test]
fn an_argument_that_the_type_of_a_told_argument_mentions_stays_a_blank() {
    let c = check(
        "mod _ (n : ℕ) (p : ℕ × Vec ℕ n) where
  cnt : L ℕ → ℕ
  cnt nil = p.0
  cnt (cons x xs) = suc (cnt xs)

stated : (a b : ℕ) (p : ℕ × Vec ℕ b) (x : ℕ) (xs : L ℕ) → cnt b p (cons x xs) ≡ suc zero
unfolding cnt
stated a b p x xs = ap suc ?

back : (a b : ℕ) (p : ℕ × Vec ℕ b) (x : ℕ) (xs : L ℕ) → cnt _ p xs ≡ zero → cnt b p (cons x xs) ≡ suc zero
unfolding cnt
back a b p x xs q = ap suc q
",
    );
    let stated = &goals(&c, "stated")[0].0;
    assert!(stated.contains("cnt _ p xs"), "{stated}");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// A told argument can mention a variable that the goal itself binds, above the call: `f (λ x'. z) … xs` under `λ z`. No variable of the context has a type that
/// mentions `z`, so none is chosen for `b : W (F zero)`, which is `W z` there: `v : W zero` would be ill typed.
#[test]
fn a_told_argument_that_mentions_a_binder_of_the_goal_fits_no_type_of_the_context() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

mod _ (F : ℕ → ℕ) (b : W (F zero)) where
  f : L ℕ → ℕ
  f nil = zero
  f (cons x xs) = suc (plus (F x) (f xs))

abbrev comp : (ℕ → ℕ) → ℕ → ℕ
comp g = λ z. suc (g z)

stated : (v : W zero) (xs : L ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ z. f (λ _. z) (mk z) (cons zero xs)) (λ z. suc zero)
unfolding f
stated v xs = ap comp ?
",
    );
    let stated = &goals(&c, "stated")[0].0;
    assert!(stated.contains("elim xs as"), "{stated}");
    assert!(!stated.contains(" v xs"), "{stated}");
}

/// A value that a goal's context keeps stands over the variables before its own line alone. Nothing is chosen in it, however many binders of its own it has: `w`, which comes
/// later, is not in scope there.
#[test]
fn nothing_is_chosen_in_a_value_that_the_context_keeps() {
    let c = check(
        "data K : Type 0 where
  kk : K

abbrev len : (A : Type 0) → K → L A → ℕ
len = λ (A : Type 0) (unused : K) (xs : L A). elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → h) ↦ suc h ]

t : (xs : L ℕ) → K → len ℕ kk (cons zero xs) ≡ suc (len ℕ kk xs)
t xs = let e : len ℕ kk (cons zero xs) ≡ suc (len ℕ kk xs) = refl in let h : ℕ → ℕ → ℕ = λ a b. elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → g) ↦ suc g ] in λ w. ?
",
    );
    let context = &decl(&c, "t").goals[0].context;
    let h = context
        .iter()
        .find(|e| e.name == "h")
        .expect("a line for h");
    let value = &h.value.as_ref().expect("a value").glued;
    assert_eq!(value, "λ a b. len ℕ _ xs");
}

/// Inside a block the bare name of a function of the block means the call at the block's own variables. So those stand for its first arguments when a later one is
/// chosen: `two` means `two a` here, and `u : W a` fits where `v : W m`, which stands further out, does not.
#[test]
fn what_the_bare_name_stands_for_is_held_against_the_type_of_a_later_argument() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

mod _ (a : ℕ) where
  mod _ (w : W a) where
    mutual
      one : L ℕ → ℕ
      one nil = zero
      one (cons x xs) = suc (two xs)
      two : L ℕ → ℕ
      two nil = zero
      two (cons x xs) = one xs

  i : (P : ℕ → Type 0) (m : ℕ) (v : W m) (u : W a) (x : ℕ) (xs : L ℕ) → P (one u (cons x xs))
  unfolding one
  i P m v u x xs = ?
",
    );
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two u xs))");
}

/// A case of an `elim` cannot name the variable that the `elim` matches, so that one is not chosen: in the case for `suc m` it is `m`, and in the case for `zero` a
/// constructor.
#[test]
fn what_an_enclosing_elim_matches_is_not_chosen() {
    let c = check(&format!(
        "{}j : (P : ℕ → Type 0) (n : ℕ) (xs : L ℕ) → P (one zero (cons zero xs))
unfolding one
j P n xs = elim n [ zero ↦ ? | suc m ↦ ? ]
",
        one_and_two("(k : ℕ)", "zero")
    ));
    let shown: Vec<String> = goals(&c, "j").into_iter().map(|g| g.1).collect();
    assert_eq!(shown, ["P (suc (two 0 xs))", "P (suc (two m xs))"]);
}

/// A function's declared type can end in a name for a function type, so that a call has more arguments than the type has arrows. What stands before the name is chosen
/// all the same. (Met in Rattle's logic: `name : List Val → ℕ → W 𝓤 Val`.)
#[test]
fn a_declared_type_that_ends_in_a_name_for_a_function_type_is_read_as_far_as_it_goes() {
    let c = check(
        "abbrev T2 : Type 0
T2 = ℕ → ℕ

mod _ (k : ℕ) where
  mutual
    one : L ℕ → T2
    one nil = λ m. m
    one (cons x xs) = λ m. suc (two xs m)
    two : L ℕ → T2
    two nil = λ m. m
    two (cons x xs) = λ m. one xs m

i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs) x)
unfolding one
i P x xs = ?
",
    );
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two x xs x))");
}

/// Nothing is chosen for an argument whose own type mentions an argument that a told type decides: `q : W n`, with `n` decided by the type of `p`. `v : W a` would be ill typed.
#[test]
fn nothing_is_chosen_where_the_type_mentions_a_blank_that_a_type_decides() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

