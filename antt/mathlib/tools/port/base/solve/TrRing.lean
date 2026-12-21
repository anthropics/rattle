-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrLogic
import Mathlib.Tactic.Ring
/-! A normalizer for commutative semirings, rings and fields, by reflection. -/
set_option autoImplicit false
universe u v w x

open TrBase

noncomputable section
namespace Solver

/-- Natural numbers: exponents, and what is cast. -/
inductive Exp where
  | nvar (i : Nat) | lit (n : Nat) | succ (a : Exp) | add (a b : Exp) | mul (a b : Exp) | pow (a b : Exp)

inductive Expr where
  | var (i : Nat) | zero | one | nat (e : Exp)
  | add (a b : Expr) | mul (a b : Expr) | sub (a b : Expr) | div (a b : Expr) | neg (a : Expr) | inv (a : Expr)
  | pow (a : Expr) (e : Exp) | nsmul (e : Exp) (a : Expr)

def Exp.run (σ : List Nat) (e : Exp) : Nat :=
  e.rec (fun i => nth 0 σ i) (fun n => n) (fun _ a => a + 1) (fun _ _ a b => a + b) (fun _ _ a b => a * b) (fun _ _ a b => a ^ b)

/-- The same over the native operations. -/
def Exp.fast (_ σ : List Nat) (e : Exp) : Nat :=
  e.rec (fun i => nth 0 σ i) (fun n => n) (fun _ a => a.succ) (fun _ _ a b => Fast.add a b) (fun _ _ a b => Fast.mul a b) (fun _ _ a b => Fast.pow a b)

/-- The operations that a semiring may lack. -/
structure More (α : Type u) where
  sub : α → α → α
  div : α → α → α
  neg : α → α
  inv : α → α

def Expr.run {α : Type u} [CommSemiring α] (X : More α) (ρ : List α) (σ : List Nat) (e : Expr) : α :=
  e.rec (fun i => nth 0 ρ i) 0 1 (fun e => (e.run σ : α))
    (fun _ _ a b => a + b) (fun _ _ a b => a * b) (fun _ _ a b => X.sub a b) (fun _ _ a b => X.div a b)
    (fun _ a => X.neg a) (fun _ a => X.inv a) (fun _ e a => a ^ e.run σ) (fun e _ a => e.run σ • a)

/-- The coefficient (p - n) / d. -/
structure Co where
  p : Nat
  n : Nat
  d : Nat

/-- Normal forms: sums of terms, products of powers, and their bases. -/
inductive Nf where
  | zero | one | var (i : Nat) | cast (i : Nat) | inv (t : Nf) | term (c : Co) (m r : Nf) | fac (b e r : Nf)

structure Flags where
  ring : Bool
  field : Bool
  char0 : Bool

def byOrd {β : Type u} (o : Ordering) (l e g : β) : β := o.rec l e g
def cmpNat (a b : Nat) : Ordering := pick (Fast.beq a b) .eq (pick (Fast.ble a b) .lt .gt)
def cmpTag (a b : Nat) : Ordering := pick (Nat.beq a b) .eq (pick (Nat.ble a b) .lt .gt)
def andThen (o p : Ordering) : Ordering := byOrd o .lt p .gt

def Co.of (n : Nat) : Co := ⟨n, 0, 1⟩
def Co.minus : Co := ⟨0, 1, 1⟩
def Co.mul (a b : Co) : Co :=
  ⟨Fast.add (Fast.mul a.p b.p) (Fast.mul a.n b.n), Fast.add (Fast.mul a.p b.n) (Fast.mul a.n b.p), Fast.mul a.d b.d⟩
def Co.addable (F : Flags) (a b : Co) : Bool :=
  pick (Fast.beq a.d b.d) true (both F.char0 (both (Nat.ble 1 a.d) (Nat.ble 1 b.d)))
def Co.add (a b : Co) : Co :=
  pick (Fast.beq a.d b.d) ⟨Fast.add a.p b.p, Fast.add a.n b.n, a.d⟩
    ⟨Fast.add (Fast.mul a.p b.d) (Fast.mul b.p a.d), Fast.add (Fast.mul a.n b.d) (Fast.mul b.n a.d), Fast.mul a.d b.d⟩
def Co.cancel (F : Flags) (c : Co) : Co := pick F.ring ⟨Fast.sub c.p c.n, Fast.sub c.n c.p, c.d⟩ c
def euclid (fuel : Nat) : Nat → Nat → Nat :=
  fuel.rec (fun _ n => n) fun _ ih m n => pick (Nat.beq m 0) n (ih (Nat.modCore n m) m)
def divides (g n : Nat) : Bool := Nat.beq (Nat.modCore n g) 0
def Co.over (c : Co) (g : Nat) : Co :=
  pick (both (Nat.ble 2 g) (both (divides g c.d) (both (divides g c.p) (divides g c.n)))) ⟨Nat.div c.p g, Nat.div c.n g, Nat.div c.d g⟩ c
def Co.lowest (F : Flags) (c : Co) : Co :=
  pick (both F.char0 (Nat.ble 2 c.d)) (c.over (euclid 400 c.d (Fast.add c.p c.n))) c
def Co.norm (F : Flags) (c : Co) : Co := (c.cancel F).lowest F
def Co.isZero (c : Co) : Bool := both (Nat.beq c.p 0) (Nat.beq c.n 0)
def Co.isOne (c : Co) : Bool := both (Nat.beq c.p 1) (both (Nat.beq c.n 0) (Nat.beq c.d 1))
def Co.isUnit (c : Co) : Bool := both (Nat.beq (Fast.add c.p c.n) 1) (Nat.beq c.d 1)
def Co.cmp (a b : Co) : Ordering := andThen (cmpNat a.p b.p) (andThen (cmpNat a.n b.n) (cmpNat a.d b.d))
def Co.pow (F : Flags) (c : Co) (k : Nat) : Co := k.rec (.of 1) fun _ ih => (ih.mul c).norm F
def Co.invertible (F : Flags) (c : Co) : Bool :=
  pick c.isUnit true (both F.char0 (pick (Nat.beq c.n 0) true (Nat.beq c.p 0)))
def Co.inv (c : Co) : Co := pick (Nat.beq c.n 0) ⟨c.d, 0, c.p⟩ ⟨0, c.d, c.n⟩

namespace Nf
def tag (t : Nf) : Nat :=
  t.rec 0 1 (fun _ => 2) (fun _ => 3) (fun _ _ => 4) (fun _ _ _ _ _ => 5) (fun _ _ _ _ _ _ => 6)
def onVar {β : Type} (t : Nf) (k : Nat → β) (d : β) : β :=
  t.rec d d k (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onCast {β : Type} (t : Nf) (k : Nat → β) (d : β) : β :=
  t.rec d d (fun _ => d) k (fun _ _ => d) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onInv {β : Type} (t : Nf) (k : Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun s _ => k s) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onTerm {β : Type} (t : Nf) (k : Co → Nf → Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun c m r _ _ => k c m r) (fun _ _ _ _ _ _ => d)
def onFac {β : Type} (t : Nf) (k : Nf → Nf → Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) (fun b e r _ _ _ => k b e r)
def is (t : Nf) (k : Nat) : Bool := Nat.beq t.tag k

def cmp (a : Nf) : Nf → Ordering :=
  a.rec (fun b => cmpTag 0 b.tag) (fun b => cmpTag 1 b.tag)
    (fun i b => b.onVar (cmpNat i) (cmpTag 2 b.tag)) (fun i b => b.onCast (cmpNat i) (cmpTag 3 b.tag))
    (fun _ s b => b.onInv s (cmpTag 4 b.tag))
    (fun c _ _ m r b => b.onTerm (fun c' m' r' => andThen (m m') (andThen (c.cmp c') (r r'))) (cmpTag 5 b.tag))
    (fun _ _ _ x e r b => b.onFac (fun x' e' r' => andThen (x x') (andThen (e e') (r r'))) (cmpTag 6 b.tag))

def cons (c : Co) (m r : Nf) : Nf := pick c.isZero r (term c m r)
def const (c : Co) : Nf := cons c one zero
def unit : Nf := term (.of 1) one zero
def atom (b : Nf) : Nf := term (.of 1) (fac b unit one) zero

/-- The term c m, with f adding what follows it, merged into t. -/
def merge (F : Flags) (c : Co) (m r : Nf) (f : Nf → Nf) (t : Nf) : Nf :=
  t.rec (term c m r) (term c m (f one)) (fun i => term c m (f (var i))) (fun i => term c m (f (cast i)))
    (fun s _ => term c m (f (inv s)))
    (fun c' m' r' _ ih => byOrd (m.cmp m') (term c' m' ih)
      (pick (c.addable F c') (cons ((c.add c').norm F) m (f r')) (term c m (f (term c' m' r'))))
      (term c m (f (term c' m' r'))))
    (fun b e r' _ _ _ => term c m (f (fac b e r')))
def add (F : Flags) (s : Nf) : Nf → Nf :=
  s.rec (fun t => t) (term (.of 1) one) (fun i => term (.of 1) (var i)) (fun i => term (.of 1) (cast i))
    (fun s _ => term (.of 1) (inv s)) (fun c m r _ ih => merge F c m r ih) (fun b e r _ _ _ => term (.of 1) (fac b e r))

def plain : Flags := ⟨false, false, false⟩
def mergeM (x e r : Nf) (f : Nf → Nf) (t : Nf) : Nf :=
  t.rec (fac x e (f zero)) (fac x e r) (fun i => fac x e (f (var i))) (fun i => fac x e (f (cast i)))
    (fun s _ => fac x e (f (inv s))) (fun c m r' _ _ => fac x e (f (term c m r')))
    (fun y g s _ _ ih => byOrd (x.cmp y) (fac y g ih) (fac x (add plain e g) (f s)) (fac x e (f (fac y g s))))
def mulM (a : Nf) : Nf → Nf :=
  a.rec (fac zero unit) (fun b => b) (fun i => fac (var i) unit) (fun i => fac (cast i) unit)
    (fun s _ => fac (inv s) unit) (fun c m r _ _ => fac (term c m r) unit) (fun x e r _ _ ih => mergeM x e r ih)

def scale (F : Flags) (c : Co) (m t : Nf) : Nf :=
  t.rec zero (term c m zero) (fun i => term c (fac (var i) unit m) zero) (fun i => term c (fac (cast i) unit m) zero)
    (fun s _ => term c (fac (inv s) unit m) zero) (fun c' m' _ _ ih => cons ((c.mul c').norm F) (m.mulM m') ih)
    (fun b e r _ _ _ => term c (m.mulM (fac b e r)) zero)
def mul (F : Flags) (s t : Nf) : Nf :=
  s.rec zero t (fun i => scale F (.of 1) (var i) t) (fun i => scale F (.of 1) (cast i) t) (fun s _ => scale F (.of 1) (inv s) t)
    (fun c m _ _ ih => add F (scale F c m t) ih) (fun b e r _ _ _ => scale F (.of 1) (fac b e r) t)
def neg (F : Flags) (t : Nf) : Nf := scale F .minus one t

def powM (m e : Nf) : Nf :=
  m.rec (fac zero e one) one (fun i => fac (var i) e one) (fun i => fac (cast i) e one) (fun s _ => fac (inv s) e one)
    (fun c m r _ _ => fac (term c m r) e one) (fun b f _ _ _ ih => fac b (mul plain f e) ih)
def times (F : Flags) (s : Nf) (k : Nat) : Nf := k.rec unit fun _ ih => mul F ih s
def powN (F : Flags) (s : Nf) (k : Nat) : Nf :=
  s.onTerm (fun c m r => pick (r.is 0) (cons (c.pow F k) (m.powM (term (.of k) one zero)) zero) (times F s k)) (times F s k)
def powV (s e : Nf) : Nf :=
  s.onTerm (fun c m r => pick (r.is 0)
      (term (.of 1) (pick c.isOne (m.powM e) ((fac (term c one zero) e one).mulM (m.powM e))) zero)
      (term (.of 1) (fac s e one) zero))
    (term (.of 1) (fac s e one) zero)
def pow (F : Flags) (s e : Nf) : Nf :=
  e.rec unit s (fun i => powV s (var i)) (fun i => powV s (cast i)) (fun t _ => powV s (inv t))
    (fun c m _ _ ih => mul F (pick (m.is 1) (powN F s (Nat.add c.p c.n)) (powV s (term c m zero))) ih)
    (fun b f r _ _ _ => powV s (fac b f r))

def invC (F : Flags) (c : Co) : Nf := pick (c.invertible F) (const c.inv) (atom (inv (term c one zero)))
def invB (F : Flags) (b : Nf) : Nf :=
  b.onInv (fun t => pick (t.is 5) t (atom t))
    (b.onTerm (fun c m r => pick (both (m.is 1) (r.is 0)) (invC F c) (atom (inv b))) (atom (inv b)))
def invM (F : Flags) (m : Nf) : Nf :=
  m.rec zero unit (fun i => atom (inv (var i))) (fun i => atom (inv (cast i))) (fun s _ => atom (inv (inv s)))
    (fun c m r _ _ => atom (inv (term c m r))) (fun b e _ _ _ ih => mul F (pow F (invB F b) e) ih)
def inverse (F : Flags) (s : Nf) : Nf :=
  pick (s.is 0) zero (s.onTerm (fun c m r => pick (r.is 0) (mul F (invC F c) (invM F m)) (atom (inv s))) (atom (inv s)))
end Nf

def Exp.norm (e : Exp) : Nf :=
  e.rec (fun i => .atom (.cast i)) (fun n => .const (.of n)) (fun _ a => Nf.add Nf.plain a .unit)
    (fun _ _ a b => Nf.add Nf.plain a b) (fun _ _ a b => Nf.mul Nf.plain a b) (fun _ _ a b => Nf.pow Nf.plain a b)

def Expr.norm (F : Flags) (e : Expr) : Nf :=
  e.rec (fun i => .atom (.var i)) .zero .unit (fun e => e.norm)
    (fun _ _ a b => Nf.add F a b) (fun _ _ a b => Nf.mul F a b) (fun _ _ a b => pick F.ring (Nf.add F a (Nf.neg F b)) a)
    (fun _ _ a b => pick F.field (Nf.mul F a (Nf.inverse F b)) a) (fun _ a => Nf.neg F a) (fun _ a => pick F.field (Nf.inverse F a) a)
    (fun _ e a => Nf.pow F a e.norm) (fun e _ a => Nf.mul F e.norm a)

def same (a b : Nf) : Bool := byOrd (a.cmp b) false true false
def alike (F : Flags) (a b : Expr) : Bool := same (a.norm F) (b.norm F)

def equal (_ : Flags) (a b : Exp) : Bool := same a.norm b.norm

/-! What normal forms mean -/
structure Model (α : Type u) where
  ρ : Nat → α
  σ : Nat → Nat
  μ : α
  ι : Nat → α
  inv : α → α

def nval (σ : Nat → Nat) : Nf → Nat
  | .zero => 0 | .one => 1 | .var i => σ i | .cast i => σ i | .inv t => nval σ t
  | .term c m r => (c.p + c.n) * nval σ m + nval σ r
  | .fac b e r => nval σ b ^ nval σ e * nval σ r

variable {α : Type u} [CommSemiring α]
def Model.co (M : Model α) (c : Co) : α := (c.p + c.n * M.μ) * M.ι c.d
def Model.val (M : Model α) : Nf → α
  | .zero => 0 | .one => 1 | .var i => M.ρ i | .cast i => M.σ i | .inv t => M.inv (M.val t)
  | .term c m r => M.co c * M.val m + M.val r
  | .fac b e r => M.val b ^ nval M.σ e * M.val r

structure Laws (F : Flags) (M : Model α) : Prop where
  sq : M.μ * M.μ = 1
  ring : F.ring = true → 1 + M.μ = 0
  ι_one : M.ι 1 = 1
  ι_mul : ∀ a b, M.ι (a * b) = M.ι a * M.ι b
  cancel : F.char0 = true → ∀ d : Nat, d ≠ 0 → d * M.ι d = 1
  inv_mul : ∀ a b, M.inv (a * b) = M.inv a * M.inv b
  inv_inv : ∀ a, M.inv (M.inv a) = a
  inv_one : M.inv 1 = 1
  inv_zero : M.inv 0 = 0
  inv_μ : M.inv M.μ = M.μ
  inv_nat : F.char0 = true → ∀ n : Nat, M.inv n = M.ι n

def natModel (σ : Nat → Nat) : Model Nat := ⟨σ, σ, 1, fun _ => 1, fun x => x⟩
theorem nat_laws (σ : Nat → Nat) : Laws Nf.plain (natModel σ) := by
  constructor <;> simp [natModel, Nf.plain]
theorem nat_val (σ : Nat → Nat) (t : Nf) : (natModel σ).val t = nval σ t := by
  induction t with
  | term c m r h k => simp only [Model.val, nval, h, k]; simp [Model.co, natModel]
  | fac b e r h _ k => simp only [Model.val, nval, h, k]; rfl
  | inv t h => exact h
  | _ => rfl
theorem Laws.to_plain {F : Flags} {M : Model α} (h : Laws F M) : Laws Nf.plain M :=
  ⟨h.sq, nofun, h.ι_one, h.ι_mul, nofun, h.inv_mul, h.inv_inv, h.inv_one, h.inv_zero, h.inv_μ, nofun⟩

theorem pick_ind {β : Type v} (P : β → Prop) {b : Bool} {x y : β} (hx : b = true → P x) (hy : b = false → P y) : P (pick b x y) := by
  cases b
  · exact hy rfl
  · exact hx rfl
theorem ord_ind {β : Type v} (P : β → Prop) {o : Ordering} {l e g : β} (hl : P l) (he : o = .eq → P e) (hg : P g) : P (byOrd o l e g) := by
  cases o
  · exact hl
  · exact he rfl
  · exact hg
theorem fast_eq {a b : Nat} (h : Fast.beq a b = true) : a = b := Nat.eq_of_beq_eq_true ((Fast.beq_eq a b).trans h)
theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  revert h
  exact pick_ind (fun o => o = Ordering.eq → a = b) (fun e _ => fast_eq e) fun _ =>
    pick_ind (fun o => o = Ordering.eq → a = b) (fun _ => nofun) fun _ => nofun
theorem andThen_eq {o p : Ordering} (h : andThen o p = .eq) : o = .eq ∧ p = .eq := by
  cases o
  · exact nomatch h
  · exact ⟨rfl, h⟩
  · exact nomatch h
theorem Co.cmp_eq {a b : Co} (h : a.cmp b = .eq) : a = b := by
  cases a; cases b
  have h := andThen_eq h; have k := andThen_eq h.2
  cases cmpNat_eq h.1; cases cmpNat_eq k.1; cases cmpNat_eq k.2; rfl
theorem Nf.cmp_eq {a b : Nf} (h : a.cmp b = .eq) : a = b := by
  induction a generalizing b with
  | zero => cases b <;> first | rfl | exact nomatch h
  | one => cases b <;> first | rfl | exact nomatch h
  | var i => cases b <;> first | exact congrArg _ (cmpNat_eq h) | exact nomatch h
  | cast i => cases b <;> first | exact congrArg _ (cmpNat_eq h) | exact nomatch h
  | inv t ih => cases b <;> first | exact congrArg _ (ih h) | exact nomatch h
  | term c m r ih ih' =>
    cases b with
    | term c' m' r' => have h := andThen_eq h; have k := andThen_eq h.2; cases ih h.1; cases Co.cmp_eq k.1; cases ih' k.2; rfl
    | _ => exact nomatch h
  | fac x e r ih ih' ih'' =>
    cases b with
    | fac x' e' r' => have h := andThen_eq h; have k := andThen_eq h.2; cases ih h.1; cases ih' k.1; cases ih'' k.2; rfl
    | _ => exact nomatch h
theorem Nf.is_zero {t : Nf} (h : t.is 0 = true) : t = .zero := by cases t <;> first | rfl | exact nomatch h
theorem Nf.is_one {t : Nf} (h : t.is 1 = true) : t = .one := by cases t <;> first | rfl | exact nomatch h

variable {F : Flags} {M : Model α}
theorem co_mk (p n d : Nat) : M.co ⟨p, n, d⟩ = (p + n * M.μ) * M.ι d := rfl
theorem co_of (h : Laws F M) (n : Nat) : M.co (.of n) = n := by simp [Co.of, co_mk, h.ι_one]
theorem co_one (h : Laws F M) : M.co (.of 1) = 1 := by simp [co_of h]
theorem co_minus (h : Laws F M) : M.co .minus = M.μ := by simp [Co.minus, co_mk, h.ι_one]
theorem co_mul (h : Laws F M) (a b : Co) : M.co (a.mul b) = M.co a * M.co b := by
  have e : (a.p + a.n * M.μ) * (b.p + b.n * M.μ) = a.p * b.p + a.n * b.n * (M.μ * M.μ) + (a.p * b.n + a.n * b.p) * M.μ := by ring
  rw [h.sq] at e
  simp only [Co.mul, Model.co, ← Fast.add_eq, ← Fast.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h.ι_mul]
  rw [mul_mul_mul_comm, e, mul_one]
theorem co_add (h : Laws F M) {a b : Co} (k : a.addable F b = true) : M.co (a.add b) = M.co a + M.co b := by
  refine pick_ind (fun c => M.co c = M.co a + M.co b) (fun e => ?_) fun e => ?_
  · simp only [Model.co, ← Fast.add_eq, Nat.add_eq, Nat.cast_add, ← fast_eq e]; ring
  · rw [Co.addable, e] at k
    have k := both_true k; have l := both_true k.2
    have ha := h.cancel k.1 a.d (Nat.ne_of_gt (Nat.le_of_ble_eq_true l.1))
    have hb := h.cancel k.1 b.d (Nat.ne_of_gt (Nat.le_of_ble_eq_true l.2))
    simp only [Model.co, ← Fast.add_eq, ← Fast.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h.ι_mul]
    calc _ = (a.p + a.n * M.μ) * M.ι a.d * (b.d * M.ι b.d) + (b.p + b.n * M.μ) * M.ι b.d * (a.d * M.ι a.d) := by ring
      _ = _ := by rw [ha, hb, mul_one, mul_one]
theorem co_cancel (h : Laws F M) (c : Co) : M.co (c.cancel F) = M.co c := by
  refine pick_ind (fun x => M.co x = M.co c) (fun e => ?_) fun _ => rfl
  have key : ∀ k p n : Nat, ((p + k : Nat) + (n + k : Nat) * M.μ : α) = p + n * M.μ := fun k p n => by
    calc _ = p + n * M.μ + k * (1 + M.μ) := by simp only [Nat.cast_add]; ring
      _ = _ := by rw [h.ring e, mul_zero, add_zero]
  simp only [Model.co, ← Fast.sub_eq, Nat.sub_eq]
  rcases Nat.le_total c.p c.n with l | l
