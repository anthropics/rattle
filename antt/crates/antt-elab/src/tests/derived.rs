// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! §6.7: the definitions derived per data type (elab/derived.rs), read back through the kernel.

use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, Ix, SortRef, Terms, Tm, TmId};
use antt_text::names::Made;

use crate::elab::KernelRef;
use crate::session::{Checked, Prim, check_file};

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n";

fn check_within(src: &str, steps: Option<u64>) -> Checked {
    let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
    let opts =
        crate::session::CheckOptions::under(steps.map_or(limits, |it| limits.with_max_steps(it)));
    crate::session::check_file_with(src, opts)
}

fn with_checked(src: &str, f: impl FnOnce(Checked) + Send + 'static) {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.accepted(), "{:?}", c.decls);
        f(c)
    })
}

#[test]
fn shapes_of_the_derived_definitions() {
    let src = format!(
        "{NAT}
data List (A : Type 0) : Type 0 where
  nil  : List A
  cons : A → List A → List A

data Sg (A : Type 0) (B : A → Type 0) : Type 0 where
  pair : (a : A) → B a → Sg A B

data Maybe {{ℓ}} (A : Type ℓ) : Type ℓ where
  nothing : Maybe A
  just : A → Maybe A

data T3 (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
  mk : (a : A) → (b : B a) → C a b → T3 A B C

data W (A : Type 0) (B : A → Type 0) : Type 0 where
  sup : (a : A) → (B a → W A B) → W A B

data Dyn {{ℓ}} : Type (ℓ + 1) where
  dyn : (X : Type ℓ) → X → Dyn

infixr 5 ◌∷◌
data L : Type 0 where
  nl : L
  ◌∷◌ : ℕ → L → L

data Sum {{ℓ₁ ℓ₂}} (A : Type ℓ₁) (B : Type ℓ₂) : Type (ℓ₁ ⊔ ℓ₂) where
  inl : A → Sum A B
  inr : B → Sum A B

data Tr (A : Type 0) (B : A → Type 0) : Type 0 where
  leaf : Tr A B
  node : Tr A B → (a : A) → B a → Tr A B

data Un (A : Type 0) (B : A → Type 0) : Type 0 where
  un : (a : A) → ℕ → ((x : A) → B a) → ℕ → Un A B
"
    );
    with_checked(&src, |c| {
        let ty = |n: &str| c.ty(n).unwrap_or_else(|| panic!("no {n}"));
        // congruences: Eqs is plain Ids over a non-dependent telescope …
        assert_eq!(ty("ℕ.ap_zero"), "Id ℕ zero zero");
        assert_eq!(
            ty("ℕ.ap_suc"),
            "(x : ℕ) → (x' : ℕ) → Id ℕ x x' → Id ℕ (suc x) (suc x')"
        );
        assert_eq!(
            ty("List.ap_cons"),
            "(A : Type 0) → (x : A) → (x' : List A) → (x'' : A) → (x3 : List A) → Id A x x'' → Id (List A) x' x3 → Id (List A) (cons x x') (cons x'' x3)"
        );
        // … and transports the constructor side along the earlier equation over a dependent one
        assert_eq!(
            ty("Sg.ap_pair"),
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : B a) → (a' : A) → (x' : B a') → (e : Id A a a') → Id (B a) x (tr A a (λ y. B y) a' e x') → Id (Sg A B) (pair a x) (pair a' x')"
        );
        // a field mentioned only under a binder of a later field's type still counts as mentioned:
        // three fields follow it, so its tail moves through the helper `Un.tail_un_0` (the ℕ
        // between them rides in the helper's record) and every later component is a projection
        assert_eq!(
            ty("Un.tail_un_0"),
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (a' : A) → ℕ → (A → B a') → ℕ → Id A a a' → ℕ × (A → B a) × ℕ"
        );
        assert_eq!(
            ty("Un.ap_un"),
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : ℕ) → (x' : A → B a) → (x'' : ℕ) → (a' : A) → (x3 : ℕ) → (x4 : A → B a') → (x5 : ℕ) → (e : Id A a a') → Id ℕ x (Un.tail_un_0 A B a a' x3 x4 x5 e).0 → Id (A → B a) x' (Un.tail_un_0 A B a a' x3 x4 x5 e).1 → Id ℕ x'' (Un.tail_un_0 A B a a' x3 x4 x5 e).2 → Id (Un A B) (un a x x' x'') (un a' x3 x4 x5)"
        );
        // two later dependent fields: the tail moves along e₁ through the helper `T3.tail_mk_0`
        // (its binders: the scrutinee side at the dependent position, the constructor side from
        // it on, the equation; its value the Σ of the later fields moved into `B a`, `C a _`),
        // then its last component along e₂ by a bare `Prim.tr` (one field remains) — T3's
        // admission, its diag, is what checks all of it computes
        assert_eq!(
            ty("T3.tail_mk_0"),
            "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (a' : A) → (b : B a') → C a' b → Id A a a' → (x : B a) × C a x"
        );
        assert_eq!(
            ty("T3.ap_mk"),
            "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (b : B a) → (x : C a b) → (a' : A) → (b' : B a') → (x' : C a' b') → (e : Id A a a') → (e' : Id (B a) b (T3.tail_mk_0 A B C a a' b' x' e).0) → Id (C a b) x (tr (B a) b (λ y. C a y) (T3.tail_mk_0 A B C a a' b' x' e).0 e' (T3.tail_mk_0 A B C a a' b' x' e).1) → Id (T3 A B C) (mk a b x) (mk a' b' x')"
        );
        // an infinitary recursive field transported; a field strictly below the type's universe
        assert_eq!(
            ty("W.ap_sup"),
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : B a → W A B) → (a' : A) → (x' : B a' → W A B) → (e : Id A a a') → Id (B a → W A B) x (tr A a (λ y. B y → W A B) a' e x') → Id (W A B) (sup a x) (sup a' x')"
        );
        assert_eq!(
            ty("Dyn.ap_dyn"),
            "(X : Type ℓ) → (x : X) → (X' : Type ℓ) → (x' : X') → (e : Id (Type ℓ) X X') → Id X x (tr (Type ℓ) X (λ y. y) X' e x') → Id (Dyn {ℓ}) (dyn X x) (dyn X' x')"
        );
        // an operator constructor's congruence is `L.ap_◌∷◌`
        assert_eq!(
            ty("L.ap_◌∷◌"),
            "(x : ℕ) → (x' : L) → (x'' : ℕ) → (x3 : L) → Id ℕ x x'' → Id L x' x3 → Id L (x ∷ x') (x'' ∷ x3)"
        );
        // two level parameters (Id at the field's own universe, padding at the type's); a
        // hypothesis binder (after the recursive field) before a dependent external pair
        assert_eq!(
            ty("Sum.ap_inl"),
            "(A : Type ℓ₁) → (B : Type ℓ₂) → (x : A) → (x' : A) → Id A x x' → Id (Sum A B) (inl x) (inl x')"
        );
        assert_eq!(
            ty("Tr.ap_node"),
            "(A : Type 0) → (B : A → Type 0) → (x : Tr A B) → (a : A) → (x' : B a) → (x'' : Tr A B) → (a' : A) → (x3 : B a') → Id (Tr A B) x x'' → (e : Id A a a') → Id (B a) x' (tr A a (λ y. B y) a' e x3) → Id (Tr A B) (node x a x') (node x'' a' x3)"
        );
        assert!(
            ty("Sum.NoConfusion")
                .starts_with("(A : Type ℓ₁) → (B : Type ℓ₂) → Type (ℓ₁ ⊔ ℓ₂ ⊔ κ) → "),
            "{}",
            ty("Sum.NoConfusion")
        );
        // the prelude's own data types have them too (`Dec`; `Unit` is a record, not data)
        assert_eq!(
            ty("Prim.Dec.no_confusion"),
            "(A : Type ℓ) → (R : Type (ℓ ⊔ κ)) → (s : Dec A) → (t : Dec A) → (e : Id (Dec A) s t) → Prim.Dec.NoConfusion {ℓ, κ} A R s t e"
        );
        // NoConfusion / diag / no_confusion, with the universe padding κ ⊔ ℓ_Y (= κ at ℓ_Y = 0)
        assert_eq!(
            ty("ℕ.NoConfusion"),
            "Type κ → (s : ℕ) → (t : ℕ) → Id ℕ s t → Type κ"
        );
        assert_eq!(
            ty("ℕ.diag"),
            "(R : Type κ) → (s : ℕ) → ℕ.NoConfusion R s s refl"
        );
        assert_eq!(
            ty("ℕ.no_confusion"),
            "(R : Type κ) → (s : ℕ) → (t : ℕ) → (e : Id ℕ s t) → ℕ.NoConfusion R s t e"
        );
        assert_eq!(
            ty("Maybe.NoConfusion"),
            "(A : Type ℓ) → Type (ℓ ⊔ κ) → (s : Maybe A) → (t : Maybe A) → Id (Maybe A) s t → Type (ℓ ⊔ κ)"
        );
        // the diagonal case hands back the field equations and the coherence with ap_c; the rest R
        let nf = c.normal_form("ℕ.NoConfusion").expect("nf");
        assert!(
            nf.contains("zero ↦ λ e''. (Id (Id ℕ zero zero) e'' refl → R) → R"),
            "{nf}"
        );
        assert!(nf.contains("suc x ↦ λ e''. R"), "{nf}");
        assert!(
            nf.contains("((e3 : Id ℕ x x'') → Id {0} (Id ℕ (suc x) (suc x'')) e''"),
            "{nf}"
        );
    });
}

/// A `mutual` signature gets §6.7's four definitions PER SORT (each by that sort's own
/// eliminator, every other sort at the constant `Unit` motive with `tt` methods, as the spec
/// says), so injectivity and disjointness of an `Even`/`Odd` pair's constructors follow and
/// compute like ℕ's; and the course-of-values memo.
#[test]
fn a_mutual_signature_gets_no_confusion_per_sort() {
    let src = format!(
        "{NAT}
mutual
  data Even : Type 0 where
    ezero : Even
    esuc  : Odd → Even
  data Odd : Type 0 where
    osuc : Even → Odd

abbrev esucInj : (m n : Odd) → Id {{0}} Even (esuc m) (esuc n) → Id {{0}} Odd m n
esucInj m n e = Even.no_confusion {{0}} (Id {{0}} Odd m n) (esuc m) (esuc n) e (λ e₁ α. e₁)

abbrev ezeroNotEsuc : (n : Odd) → Id {{0}} Even ezero (esuc n) → (R : Type 0) → R
ezeroNotEsuc n e R = Even.no_confusion {{0}} R ezero (esuc n) e

abbrev osucInj : (m n : Even) → Id {{0}} Odd (osuc m) (osuc n) → Id {{0}} Even m n
osucInj m n e = Odd.no_confusion {{0}} (Id {{0}} Even m n) (osuc m) (osuc n) e (λ e₁ α. e₁)

-- computes on refl
abbrev c : (m : Odd) → Id {{0}} (Id {{0}} Odd m m) (esucInj m m refl) refl
c m = refl

abbrev apO : (x y : Even) → Id {{0}} Even x y → Id {{0}} Odd (osuc x) (osuc y)
apO = Odd.ap_osuc

abbrev d : (k : Even) → Even.NoConfusion {{0}} ℕ k k refl
d k = Even.diag {{0}} ℕ k
"
    );
    with_checked(&src, |c| {
        for n in [
            "Even.NoConfusion",
            "Even.no_confusion",
            "Even.diag",
            "Even.ap_ezero",
            "Even.ap_esuc",
            "Odd.NoConfusion",
            "Odd.no_confusion",
            "Odd.diag",
            "Odd.ap_osuc",
            "Even.Below",
            "Odd.rec_below",
        ] {
            assert!(c.ty(n).is_some(), "{n} not derived");
        }
        // a congruence belongs to its constructor's own sort
        for n in ["Even.ap_osuc", "Odd.ap_esuc"] {
            assert!(c.ty(n).is_none(), "{n} was derived");
        }
        assert_eq!(
            c.ty("Odd.NoConfusion").as_deref(),
            Some("Type κ → (s : Odd) → (t : Odd) → Id Odd s t → Type κ")
        );
    });
    // a mutual pair whose constructors have DEPENDENT fields with two or more fields after them:
    // each sort's own constructors get their tail helpers (keyed, like the congruences, by the
    // constructor's index in the whole signature — `omk` is its third), the congruence states its
    // equations through them, another sort's helper is not the sort's, and an inversion by the
    // clause compiler through each sort's dependent constructor computes
    let src = format!(
        "{NAT}
mutual
  data Ev (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
    estop : Ev A B C
    emk : (a : A) → (b : B a) → C a b → Od A B C → Ev A B C
  data Od (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
    omk : Ev A B C → (a : A) → (b : B a) → (c : C a b) → Od A B C

data QO (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Od A B C → Type 0 where
  qo : (e : Ev A B C) → (a : A) → (b : B a) → (c : C a b) → QO A B C (omk e a b c)

abbrev unqo : {{A : Type 0}} {{B : A → Type 0}} {{C : (a : A) → B a → Type 0}} → (e : Ev A B C) → (a : A) → (b : B a) → (c : C a b) → QO A B C (omk e a b c) → C a b
unqo e a b c (qo e' a' b' c') = c'

data QE (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Ev A B C → Type 0 where
  qe : (a : A) → (b : B a) → (c : C a b) → (o : Od A B C) → QE A B C (emk a b c o)

abbrev unqe : {{A : Type 0}} {{B : A → Type 0}} {{C : (a : A) → B a → Type 0}} → (a : A) → (b : B a) → (c : C a b) → (o : Od A B C) → QE A B C (emk a b c o) → C a b
unqe a b c o (qe a' b' c' o') = c'

abbrev movedO : (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) (a : A) (b : B a) (c : C a b) → Id {{0}} (B a) (Od.tail_omk_1 A B C a a b c refl).0 b
movedO A B C a b c = refl

abbrev t : ℕ
t = unqo {{A = ℕ}} {{B = λ _. ℕ}} {{C = λ _ _. ℕ}} estop zero zero (suc zero) (qo estop zero zero (suc zero))

abbrev t2 : ℕ
t2 = unqe {{A = ℕ}} {{B = λ _. ℕ}} {{C = λ _ _. ℕ}} zero zero (suc (suc zero)) (omk estop zero zero zero) (qe zero zero (suc (suc zero)) (omk estop zero zero zero))
"
    );
    with_checked(&src, |c| {
        assert_eq!(
            c.ty("Od.tail_omk_1").as_deref(),
            Some(
                "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (a' : A) → (b : B a') → C a' b → Id A a a' → (x : B a) × C a x"
            )
        );
        let ap = c.ty("Ev.ap_emk").expect("Ev.ap_emk");
        assert!(
            ap.contains("Ev.tail_emk_0") && ap.contains("Ev.tail_emk_1"),
            "{ap}"
        );
        for n in ["Ev.tail_omk_1", "Od.tail_emk_0", "Od.tail_omk_0"] {
            assert!(c.ty(n).is_none(), "{n} was derived");
        }
        assert_eq!(c.normal_form("t").expect("t normalizes"), "suc zero");
        assert_eq!(
            c.normal_form("t2").expect("t2 normalizes"),
            "suc (suc zero)"
        );
    });
}

#[test]
fn what_is_derived_for_indexed_and_higher_types() {
    let src = format!(
        "{NAT}
data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
"
    );
    with_checked(&src, |c| {
        assert!(c.ty("ℕ.no_confusion").is_some());
        for n in [
            "Vec.NoConfusion",
            "S¹.NoConfusion",
            "Vec.ap_nil",
            "S¹.Below",
        ] {
            assert!(c.ty(n).is_none(), "{n} was derived");
        }
        // (an indexed family gets the course-of-values equipment, its motive over the indices)
        assert_eq!(
            c.ty("Vec.Below").as_deref(),
            Some("(A : Type 0) → ((x : ℕ) → Vec A x → Type κ) → (x : ℕ) → Vec A x → Type κ")
        );
        assert!(c.ty("Vec.below").is_some() && c.ty("Vec.rec_below").is_some());
        // (nor tail helpers: `cons`'s `n` is a dependent position with two fields after it)
        assert!(c.ty("Vec.tail_cons_0").is_none());
    });
    // naming an indexed family's helper says why there is none
    let src = format!(
        "{NAT}
data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
abbrev z : Type 1
z = Vec.tail_cons_0
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let z = c.decls.iter().find(|d| d.name == "z").expect("z");
        assert_eq!(z.errors[0].kind.name(), "NotYetSupported", "{:?}", z.errors);
        assert!(
            z.errors[0].message.finding().contains("indexed family")
                && z.errors[0].message.finding().contains("tail_c_d"),
            "{:?}",
            z.errors
        );
    });
}

/// An indexed family's `Below` by name computes like the unindexed one: the record of the motive
/// at every structural predecessor, the motive taking the predecessor's indices.
#[test]
fn indexed_below_computes() {
    let src = format!(
        "{NAT}
data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
abbrev v3 : Vec ℕ (suc (suc (suc zero)))
v3 = cons (suc zero) (cons (suc (suc zero)) (cons zero nil))
-- the step F n v H := n: `.1.0` is F at the tail's tail, i.e. its length
abbrev t : ℕ
t = (Vec.below ℕ (λ n v. ℕ) (λ n v H. n) (suc (suc (suc zero))) v3).1.0
"
    );
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(
        c.accepted(),
        "{:?}",
        c.decls
            .iter()
            .map(|d| (&d.name, &d.errors))
            .collect::<Vec<_>>()
    );
    assert_eq!(c.normal_form("t").ok().as_deref(), Some("suc zero"));
}

/// closed-term building for the tests below: variables by level under `depth` binders
struct K<'t> {
    ts: &'t Terms,
    prim: Prim,
    nat: SortRef,
}
impl K<'_> {
    fn v(&self, depth: u32, lvl: u32) -> TmId {
        self.ts.add(Tm::Var(Ix(depth - 1 - lvl)))
    }
    fn app(&self, f: TmId, xs: &[TmId]) -> TmId {
        xs.iter().fold(f, |f, x| self.ts.add(Tm::App(f, *x)))
    }
    fn l0(&self) -> antt_terms::syntax::LevelArgs {
        self.ts.level_args(&[self.ts.level(Level::constant(0))])
    }
    fn nat(&self) -> TmId {
        self.ts.add(Tm::DataTy(self.nat, self.ts.level_args(&[])))
    }
    fn id(&self, a: TmId, x: TmId, y: TmId) -> TmId {
        let h = self.ts.add(Tm::DataTy(self.prim.id, self.l0()));
        self.app(h, &[a, x, y])
    }
    fn con(&self, c: ConRef, xs: &[TmId]) -> TmId {
        let a = self.ts.args(xs);
        self.ts.add(Tm::Con(c, a))
    }
    fn refl(&self) -> TmId {
        self.con(self.prim.refl, &[])
    }
    fn def(&self, d: DefId, l0: bool) -> TmId {
        let ls = if l0 {
            self.l0()
        } else {
            self.ts.level_args(&[])
        };
        self.ts.add(Tm::Def(d, ls))
    }
    fn pi(&self, n: &str, a: TmId, b: TmId) -> TmId {
        self.ts.add(Tm::Pi(self.ts.name(n), a, b))
    }
    fn lam(&self, n: &str, b: TmId) -> TmId {
        self.ts.add(Tm::Lam(self.ts.name(n), b))
    }
    fn ty0(&self) -> TmId {
        self.ts.add(Tm::Type(self.ts.level(Level::constant(0))))
    }
}

/// The consequences matches §7.7 draws, written against the kernel directly (the way matches §7.7 itself will
/// apply them): injectivity and disjointness of ℕ's constructors from ℕ.no_confusion, and its
/// computation on refl.
#[test]
fn no_confusion_gives_injectivity_and_disjointness_and_computes() {
    with_checked(NAT, |mut c| {
        let prim = c.prim.expect("prelude");
        let kref = |n: &str| {
            c.table
                .rows()
                .map(|(_, g)| g)
                .find(|g| g.name == n)
                .expect(n)
                .kernel
        };
        let KernelRef::Sort(nat) = kref("ℕ") else {
            panic!()
        };
        let KernelRef::Con(suc) = kref("suc") else {
            panic!()
        };
        let KernelRef::Con(zero) = kref("zero") else {
            panic!()
        };
        let noconf = c
            .table
            .derived
            .get(&(nat.data.0, 0))
            .expect("derived for ℕ")
            .no_confusion_fn
            .expect("ℕ is unindexed");
        // sucInj : (m n : ℕ) → Id ℕ (suc m) (suc n) → Id ℕ m n
        //        = λ m n e. ℕ.no_confusion {0} (Id ℕ m n) (suc m) (suc n) e (λ e₁ α. e₁)
        let (ty, body) = {
            let k = K {
                ts: c.globals.terms(),
                prim,
                nat,
            };
            let cod = k.id(k.nat(), k.v(3, 0), k.v(3, 1));
            let e_ty = k.id(k.nat(), k.con(suc, &[k.v(2, 0)]), k.con(suc, &[k.v(2, 1)]));
            let ty = k.pi("m", k.nat(), k.pi("n", k.nat(), k.pi("e", e_ty, cod)));
            let kk = k.lam("e₁", k.lam("α", k.v(5, 3)));
            let r = k.id(k.nat(), k.v(3, 0), k.v(3, 1));
            let b = k.app(
                k.def(noconf, true),
                &[
                    r,
                    k.con(suc, &[k.v(3, 0)]),
                    k.con(suc, &[k.v(3, 1)]),
                    k.v(3, 2),
                    kk,
                ],
            );
            (ty, k.lam("m", k.lam("n", k.lam("e", b))))
        };
        let suc_inj = c
            .globals
            .add_definition("sucInj", &[], ty, body)
            .expect("sucInj: NoConfusion computes on suc/suc");
        // zeroNotSuc : (n : ℕ) → Id ℕ zero (suc n) → (R : Type 0) → R
        //            = λ n e R. ℕ.no_confusion {0} R zero (suc n) e
        let (ty, body) = {
            let k = K {
                ts: c.globals.terms(),
                prim,
                nat,
            };
            let e_ty = k.id(k.nat(), k.con(zero, &[]), k.con(suc, &[k.v(1, 0)]));
            let ty = k.pi("n", k.nat(), k.pi("e", e_ty, k.pi("R", k.ty0(), k.v(3, 2))));
            let b = k.app(
                k.def(noconf, true),
                &[
                    k.v(3, 2),
                    k.con(zero, &[]),
                    k.con(suc, &[k.v(3, 0)]),
                    k.v(3, 1),
                ],
            );
            (ty, k.lam("n", k.lam("e", k.lam("R", b))))
        };
        c.globals
            .add_definition("zeroNotSuc", &[], ty, body)
            .expect("zeroNotSuc: NoConfusion is R off the diagonal");
        // computation: sucInj m m refl ≡ refl, so  refl : Id (Id ℕ m m) (sucInj m m refl) refl
        let (ty, body) = {
            let k = K {
                ts: c.globals.terms(),
                prim,
                nat,
            };
            let inner = k.id(k.nat(), k.v(1, 0), k.v(1, 0));
            let lhs = k.app(k.def(suc_inj, false), &[k.v(1, 0), k.v(1, 0), k.refl()]);
            (
                k.pi("m", k.nat(), k.id(inner, lhs, k.refl())),
                k.lam("m", k.refl()),
            )
        };
        c.globals
            .add_definition("sucInjComputes", &[], ty, body)
            .expect("sucInj m m refl ≡ refl by computation");
    });
}

/// A constructor's congruence costs the square of its field count — one goal-sized `J` motive
/// per field — and no more.
/// The ratio of processor times is a loose guard against the generator regressing (its time is in no step count).
#[test]
fn wide_constructors_cost_the_square_of_their_fields() {
    fn decl(n: usize) -> String {
        format!("{NAT}data D : Type 0 where\n  c : {}D\n", "ℕ → ".repeat(n))
    }
    fn run(n: usize) -> std::time::Duration {
        antt_terms::with_large_stack(move |_| {
            let started = super::OnCpu::start();
            let c = check_within(&decl(n), None);
            let took = started.elapsed();
            assert!(c.accepted(), "{n} fields: {:?}", c.decls);
            took
        })
    }
    let (n, large_n) = (100, 400);
    let small_t = (0..3).map(|_| run(n)).min().expect("runs");
    let large_t = (0..3).map(|_| run(large_n)).min().expect("runs");
    assert!(
        large_t < small_t * 40,
        "[needs a calm machine] {n} fields took {small_t:?} but {large_n} took {large_t:?} — more than 40×"
    );
    // and past the step limit the declaration is REFUSED at its congruence, type and constructor admitted
    let refused = |max_steps: u64, n: usize, at_most: usize| {
        antt_terms::with_large_stack(move |_| {
            let src = format!("{}abbrev x : D → D\nx y = y\n", decl(n));
            let c = check_within(&src, Some(max_steps));
            let d = c.decls.iter().find(|d| d.name == "D").expect("D");
            assert_eq!(d.status, crate::session::Status::Rejected, "{d:?}");
            assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
            assert_eq!(d.errors[0].kind.name(), "ResourceLimit");
            assert_eq!(d.errors[0].limit, Some(crate::elab::error::Limit::Steps));
            assert!(
                d.errors[0].message.finding().contains("`D.ap_c`"),
                "{}",
                d.errors[0].message.finding()
            );
            let x = c.decls.iter().find(|d| d.name == "x").expect("x");
            assert_eq!(x.status, crate::session::Status::Admitted, "{x:?}");
            // and what the arena holds afterward: the prelude, the declaration, its constructors
            // and `x`; and, where the KERNEL refused the congruence, the one copy of its fifty
            // thousand nodes that was submitted, which stays as any refused candidate's does. What
            // the generator built and did not submit went with the arena's scratch region.
            assert!(
                c.globals.terms().len() < at_most,
                "{} nodes are left in the arena (the refused congruence's term alone is ≈50,000)",
                c.globals.terms().len()
            );
            d.errors[0].message.finding()
        })
    };
    let whole = check_within(&decl(200), None)
        .decls
        .last()
        .expect("D")
        .steps;
    let said = refused(whole.generated.min(whole.elaboration) / 2, 200, 90_000);
    assert!(said.contains("steps"), "{said}");
}

/// What is derived for 2,000 constructors fits the default limit.
#[test]
fn many_constructors_fit_the_default_limit() {
    let cons: String = (0..2_000)
        .map(|k| format!("  c{k} : ℕ → D → D\n"))
        .collect();
    with_checked(&format!("{NAT}data D : Type 0 where\n{cons}"), |_| ());
}

/// The kernel's steps for a recursive function with a clause for each constructor grow as their number does.
#[test]
fn a_recursion_over_many_constructors_costs_their_number() {
    fn checked(n: usize) -> u64 {
        let cons: String = (0..n).map(|k| format!("  c{k} : D → D\n")).collect();
        let clauses: String = (0..n).map(|k| format!("f (c{k} x) = f x\n")).collect();
        let src = format!(
            "{NAT}data D : Type 0 where\n  nil : D\n{cons}\nf : D → ℕ\nf nil = zero\n{clauses}"
        );
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            assert!(c.accepted(), "{n} constructors: {:?}", c.decls);
            let f = c.decls.iter().find(|d| d.name == "f").expect("f");
            f.steps.kernel
        })
    }
    let (small, large) = (checked(100), checked(400));
    assert!(large < small * 5, "{small} steps at 100, {large} at 400");
}

/// The steps of a proof that unfolds `NoConfusion` grow far more slowly than the number of constructors.
#[test]
fn a_use_of_no_confusion_costs_little_more_at_a_wide_type() {
    fn checked(n: usize) -> u64 {
        let cons: String = (0..n).map(|k| format!("  c{k} : ℕ → D\n")).collect();
        let src = format!(
            "{NAT}data D : Type 0 where
{cons}
inj : (a b : ℕ) → Id D (c0 a) (c0 b) → Id ℕ a b
inj a b refl = refl
"
        );
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            assert!(c.accepted(), "{n} constructors: {:?}", c.decls);
            let inj = c.decls.iter().find(|d| d.name == "inj").expect("inj");
            inj.steps.kernel
        })
    }
    let (narrow, wide) = (checked(2), checked(256));
    assert!(
        wide < narrow + 128,
        "{narrow} kernel steps at 2 constructors, {wide} at 256"
    );
}
