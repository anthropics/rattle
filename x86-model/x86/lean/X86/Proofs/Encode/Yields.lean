-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Parsed
public import X86.Proofs.Encode.Reads

/-! What each reader yields can be written with the prefixes that were read. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {sz : Size}

/-- A head that was read, the variant it selected, and the next byte. -/
structure Seen where
  d : Dialect
  h : Head
  v : Variant
  m : Byte
  parsed : Parsed d h
  high : d.is64Bit = false → h.v4 = 0
  encoding : v.encoding = h.encoding
  holds : ∀ c ∈ v.conditions, test d h m c
  scale : dispScale h v.tuple ∈ scales
  first : ∃ read, (linesAt h.opcodeKey h.encoding).find? (·.1.conditions.all (test d h m)) =
    some (v, read)

inductive Stage | start | modrm | address | bare
  deriving DecidableEq

/-- How far reading is, and the bytes needed for the address and constants so far. -/
structure Spot where
  stage : Stage
  spent : Nat

def Spot.sawModrm (p : Spot) : Spot := ⟨if p.stage = .address then .address else .modrm, p.spent⟩
def Spot.sawRm (p : Spot) (n : Nat) : Spot := ⟨.address, p.spent + n⟩
def Spot.sawImm (p : Spot) (n : Nat) : Spot :=
  ⟨if p.stage = .start then .bare else p.stage, p.spent + n⟩
def Spot.hasModrm (p : Spot) : Bool := p.stage == .modrm || p.stage == .address

structure At (d : Dialect) (h : Head) (m : Byte) (t : TupleType) (p : Spot) (s : DecodeState)
    (bs : List Byte) : Prop where
  dialect : s.dialect = d
  head : s.head = { h with modrm := s.head.modrm }
  tuple : s.tuple = t
  fresh : p.stage ≠ .address → s.address = none
  modrm : s.head.modrm = some m ∨ s.head.modrm = none ∧ p.hasModrm = false ∧
    (p.stage = .start → bs.head?.getD m = m)
  room : headLength h + flag s.head.modrm.isSome + p.spent + bs.length ≤ maxLength

def Yields (w : Seen) (m : DecodeM α) (p : Spot) (Q : α → Spot → Prop) : Prop :=
  ∀ s bs a s' bs', At w.d w.h w.m w.v.tuple p s bs → run m s bs = some ((a, s'), bs') →
    ∃ q, At w.d w.h w.m w.v.tuple q s' bs' ∧ Q a q

theorem At.read {d h m t p s bs a s' bs'} (x : At d h m t p s bs) (n : p.stage ≠ .bare)
    (e : run DecodeM.modrm s bs = some ((a, s'), bs')) : a = m ∧ At d h m t p.sawModrm s' bs' := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
  have f : p.sawModrm.stage ≠ .address → s.address = none := by
    intro a; apply x4; intro b; simp [Spot.sawModrm, b] at a
  rcases x5 with k | ⟨k, k2, k3⟩
  · rw [run_modrm k] at e; cases e; exact ⟨rfl, x1, x2, x3, f, .inl k, x6⟩
  · cases bs <;> simp [DecodeM.modrm, run_bind, run_head, k, run_parse, Parser.feed_byte,
      Parser.feed_byte_nil, changeHead, run_change, run_pure] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    have := k3 (by obtain ⟨st, _⟩ := p; cases st <;> simp [Spot.hasModrm] at n k2 ⊢)
    simp at this; subst this
    exact ⟨rfl, x1, by rw [x2], x3, f, .inl rfl, by simp [k, flag, Spot.sawModrm] at x6 ⊢; omega⟩

variable {w : Seen} {p : Spot}

namespace Yields
variable {Q : α → Spot → Prop}

theorem bind {m : DecodeM β} {k : β → DecodeM α} (x : Yields w m p fun a q => Yields w (k a) q Q) :
    Yields w (m >>= k) p Q := by
  intro s bs a s' bs' t e
  obtain ⟨⟨⟨b, s₁⟩, bs₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
  obtain ⟨q, t, y⟩ := x _ _ _ _ _ t e₁
  exact y _ _ _ _ _ t e₂

theorem pure {a} (k : Q a p) : Yields w (Pure.pure a) p Q := by
  intro s bs a s' bs' t e
  rw [run_pure] at e; cases e; exact ⟨_, t, k⟩

theorem map {m : DecodeM β} {g : β → α} (x : Yields w m p fun a q => Q (g a) q) :
    Yields w (do return g (← m)) p Q :=
  bind fun s bs a s' bs' t e => let ⟨q, t, k⟩ := x s bs a s' bs' t e; ⟨q, t, pure k⟩

theorem invalid : Yields w DecodeM.invalid p Q := fun _ _ _ _ _ _ e => by simp [run_invalid] at e

theorem ite {b : Bool} {x y : DecodeM α} (yes : b = true → Yields w x p Q)
    (no : b = false → Yields w y p Q) : Yields w (if b then x else y) p Q := by
  cases b; exact no rfl; exact yes rfl

theorem state {Q} (k : ∀ o a u, Q ⟨w.d, { w.h with modrm := o }, w.v.tuple, a, u⟩ p) :
    Yields w DecodeM.state p Q := by
  intro s bs a s' bs' t e
  rw [run_state] at e; cases e
  refine ⟨_, t, ?_⟩
  have := k s.head.modrm s.address s.unused
  rwa [← t.dialect, ← t.head, ← t.tuple] at this

theorem head {Q} (k : ∀ o, Q { w.h with modrm := o } p) : Yields w DecodeM.head p Q :=
  map (state fun o _ _ => k o)
theorem dialect {Q} (k : Q w.d p) : Yields w DecodeM.dialect p Q := map (state fun _ _ _ => k)
theorem long {Q} (k : Q w.d.is64Bit p) : Yields w in64BitMode p Q := map (dialect k)
theorem require {b Q} (k : b = true → Q () p) : Yields w (DecodeM.require b) p Q :=
  ite (fun e => pure (k e)) fun _ => invalid

theorem consume {g Q} (k : Q () p) : Yields w (DecodeM.consume g) p Q := by
  intro s bs a s' bs' t e
  rw [DecodeM.consume, run_change] at e; cases e
  exact ⟨_, ⟨t.1, t.2, t.3, t.4, t.5, t.6⟩, k⟩

theorem modrm {Q} (n : p.stage ≠ .bare) (k : Q w.m p.sawModrm) : Yields w DecodeM.modrm p Q :=
  fun _ _ _ _ _ t e => let ⟨a, t⟩ := t.read n e; ⟨_, t, a ▸ k⟩

theorem saw : p.sawModrm.stage ≠ .bare := by simp only [Spot.sawModrm]; split <;> simp

theorem isRegister {x y : DecodeM α} (n : p.stage ≠ .bare)
    (yes : (w.m.field 6 2 == 3) = true → Yields w x p.sawModrm Q)
    (no : (w.m.field 6 2 == 3) = false → Yields w y p.sawModrm Q) :
    Yields w (do if ← DecodeM.isRegister then x else y) p Q := bind (map (modrm n (ite yes no)))

/-- ModRM may be read, and no address was. -/
abbrev Early (p : Spot) : Prop := (p.stage == .start || p.stage == .modrm) = true

theorem Early.open (e : Early p) : p.stage ≠ .bare := by intro h; simp [Early, h] at e
theorem Early.saw (e : Early p) : Early p.sawModrm := by
  obtain ⟨st, _⟩ := p; cases st <;> first | rfl | cases e

theorem narrow (l : w.d.is64Bit = false) : w.h.x4 = 0 := by
  have v := w.parsed.valid
  have t := w.parsed.tidy
  have := @long_of_apx w.d
  have := t.legacy; have := t.rex2
  cases e : w.h.encoding <;> cases r : w.h.rex2 <;> simp_all [headValid, escapeValid]

theorem mono {m : DecodeM α} {R} (x : Yields w m p R) (k : ∀ a q, R a q → Q a q) : Yields w m p Q :=
  fun s bs a s' bs' t e => let ⟨q, t, y⟩ := x s bs a s' bs' t e; ⟨q, t, k a q y⟩

theorem At.take {d h m t s bs bs' n} (x : At d h m t p s bs) (e : bs.length = n + bs'.length) :
    At d h m t (p.sawImm n) s bs' := by
  obtain ⟨st, k⟩ := p
  refine ⟨x.1, x.2, x.3, fun a => x.4 ?_, x.5.imp id ?_, ?_⟩
  · cases st <;> simp_all [Spot.sawImm]
  · cases st <;> simp_all [Spot.sawImm, Spot.hasModrm]
  · have := x.6; simp only [Spot.sawImm] at *; omega

end Yields
open Yields (Early)

def RegOk (w : Seen) (r : RegField) : Prop := r.fits w.d w.h ∧ Within r.number w.h.r

def VvvvOk (w : Seen) (r : RegField) : Prop :=
  r.fits w.d w.h ∧ bit4 r.number ≤ bit4 w.h.v4 ∧ (w.h.encoding = .legacy → r.number % 16 = 0) ∧
    (w.d.is64Bit = false → r.number % 16 < 8) ∧ r.needsRex = false

def rmBytes (long : Bool) (size : Size16Up) (how : Bool → Writing) : RmField → Option RmBytes
  | .inOpcode r | .reg r => some ⟨3, r.number % 8, []⟩
  | .mem origin disp sib => addressBytes long size (how sib) disp origin
  | .vsib base index scale disp => withSib (how true) scale index disp base

/-- The operand fits in `n` bytes. Unless it is loose, it does so with the ModRM bits that were
read, too. -/
structure RmOk (w : Seen) (loose : Bool) (size : Size16Up) (x : RmField) (n : Nat) : Prop where
  fits : x.register.fits w.d w.h
  base : Within x.baseNumber w.h.b
  index : Within x.indexNumber (w.h.x + w.h.x4)
  vector : ∀ r, x.vectorIndex = some r → VvvvOk w r
  short : ∃ rb, rmBytes w.d.is64Bit size (⟨dispScale w.h w.v.tuple, 0, ·⟩) x = some rb ∧
    rb.rest.length ≤ n
  kind : loose = false → x.bare = false → (w.m.field 6 2 == 3) = x.isRegister
  exact : loose = false → x.bare = false → ∃ rb, rmBytes w.d.is64Bit size
    (⟨dispScale w.h w.v.tuple, w.m.field 6 2, · || w.m.field 0 3 == 4⟩) x = some rb ∧
    rb.rest.length ≤ n ∧ rb.modBits = w.m.field 6 2 ∧ rb.rm = w.m.field 0 3

/-- Conditions that stay true when prefixes are dropped. -/
def lasting : When → Bool
  | .w .size32 | .apx | .only64 | .not64 | .has _ | .amd | .intel => true
  | _ => false

def Granted (w : Seen) (T : Slots) : Need → Prop
  | .holds c => lasting c ∧ test w.d w.h w.m c
  | .fails c => lasting c ∧ c ≠ .w .size32 ∧ test w.d w.h w.m c = false
  | .either c e => lasting c ∧ lasting e ∧ (test w.d w.h w.m c ∨ test w.d w.h w.m e)
  | .encoding e => w.h.encoding = e
  | .notEncoding e => w.h.encoding ≠ e
  | .mmx => isMmx w.h
  | .notMmx => isMmx w.h = false ∧ T.contains .split
  | .noRounding => ¬(w.h.evexB ∧ w.m.field 6 2 = 3)
  | .tracked => ¬(w.h.prefix3E ∧ w.h.seg.getD .ds = .ds)
  | .impossible => False

/-- The operands can be written with the prefixes that were read and `n` more bytes. -/
structure Ok (w : Seen) (T : Slots) (o : Operands) (n : Nat) : Prop where
  size : ∀ s, o.size = some s → ((s == .b16) != (w.d.mode.codeSize == .b16)) → w.h.prefix66
  addr : ∀ s, o.addressSize = some s → s ≠ w.d.mode.codeSize → w.h.prefix67
  seg : ∀ s, o.seg = some s → s = w.h.seg.getD (usualSeg (o.rm.bind (·.base)))
  rep : ∀ r, o.rep = some r → r ≠ .none → w.h.rep ≠ .none
  low : o.low = w.h.opcode.toNat % align T
  reg : ∀ r, o.reg = some r → RegOk w r
  vvvv : ∀ r, o.vvvv = some r → VvvvOk w r
  rm : ∃ k, k + o.imm.length ≤ n ∧ ∀ x, o.rm = some x →
    RmOk w (T.contains .loose) (o.addressSize.getD w.d.mode.codeSize) x k
  length : ∀ l, o.length = some l → l.code = lengthOf w.h w.m
  rounding : o.rounding.isSome → w.h.evexB ∧ w.m.field 6 2 = 3
  mask : o.mask.getD 0#3 ≠ 0#3 ∨ o.zeroing → w.h.encoding = .evex
  wide : o.w → w.h.w
  lock : o.lock → w.h.lock
  noTrack : o.noTrack → w.h.prefix3E ∧ w.h.seg.getD .ds = .ds
  broadcast : T.contains .broadcast → o.broadcast =
    (o.rm.any (·.isMemory) && (w.h.evexB && (broadcastBytes w.v.tuple).isSome))
  nd : o.nd → w.h.nd
  recorded : ∀ x, o.recorded = some x → x = w.h.opcode.zext 3 ++ w.m
  needs : ∀ x ∈ o.needs, Granted w T x

/-- What the line must ensure. -/
structure Allows (w : Seen) (T : Slots) (p : Spot) : Prop where
  length : T.contains .length → lengthOf w.h w.m < 3
  vexOnly : T.contains .vexOnly → w.h.encoding ≠ .evex
  modrm : T.contains .modrm → p.stage ≠ .bare
  early : T.contains .rm → T.contains .modrm → Early p
  isReg : T.contains .isReg → w.m.field 6 2 = 3

structure Leaves (T : Slots) (p q : Spot) : Prop where
  modrm : T.contains .immFirst = false → p.stage ≠ .bare → q.stage ≠ .bare
  early : T.contains .immFirst = false → T.contains .operand = false → Early p → Early q
  seen : (p.hasModrm || T.contains .operand) → q.hasModrm

def Arrives (w : Seen) (T : Slots) (R : α → Operands → Prop) (p : Spot) (a : α) (q : Spot) : Prop :=
  ∃ o n, R a o ∧ Only T o ∧ Ok w T o n ∧ p.spent + n ≤ q.spent ∧ Leaves T p q

/-- Whatever the reader yields is related by `R` to operands that can be written. -/
structure Gets (w : Seen) (T : Slots) (m : DecodeM α) (R : α → Operands → Prop) : Prop where
  out : ∀ p, Allows w T p → Yields w m p (Arrives w T R p)

structure Undoes (w : Seen) (T : Slots) (m : DecodeM α) (write : α → Operands) : Prop where
  gets : Gets w T m fun a o => o = write a

/-- Operands that can be written in `n` bytes after ModRM. -/
structure Gives (w : Seen) (T : Slots) (o : Operands) (n : Nat) : Prop where
  only : Only T o
  ok : Ok w T o n

variable {T U V : Slots} {m x y z : DecodeM α} {R : α → Operands → Prop} {o o' : Operands}
  {n k : Nat} {q r : Spot}

theorem not_both (ok : follows T U) (s) (f : fieldSlots.contains s) :
    T.contains s = false ∨ U.contains s = false :=
  apart_at (Bool.and_eq_true_iff.1 ok).1 s (List.mem_of_elem_eq_true f)

theorem either {a b : Option α} {P : α → Prop} (x : ∀ s, a = some s → P s)
    (y : ∀ s, b = some s → P s) : ∀ s, a.or b = some s → P s := by
  cases a; exact y; exact x

theorem both {a b : Bool} {P : Prop} (x : a → P) (y : b → P) (e : a || b) : P :=
  (Bool.or_eq_true_iff.1 e).elim x y

theorem Granted.mono {c} (g : Granted w T c) (k : T.contains .split → U.contains .split) :
    Granted w U c := by
  cases c <;> first | exact g | exact ⟨g.1, k g.2⟩

theorem RmOk.mono {a b s x} (h : RmOk w a s x n) (l : b = false → a = false) : RmOk w b s x n :=
  { h with kind := fun e => h.kind (l e), exact := fun e => h.exact (l e) }

theorem RmOk.resize {a s t x} (h : RmOk w a s x n) (e : x.isMemory = false) : RmOk w a t x n := by
  cases x <;> cases e <;> exact { h with }

theorem lacks (f : wellFormed T) (s t) (m : [(.memory, .operand), (.memory, .seg), (.memory, .addr),
    (.operand, .rm), (.broadcast, .memory)].contains (s, t))
    (e : T.contains t = false) : T.contains s = false := by
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, decide_eq_true_eq] at m
  rcases m with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp_all [wellFormed, implies]

namespace Gives
variable (g : Gives w T o n) (h : Gives w U o' k) (ok : follows T U)
include g

theorem inRegister (e : T.contains .memory = false) : o.rm.any (·.isMemory) = false := by
  have : o.needs.any Need.never = false := List.any_eq_false.2 fun c m => by
    have := g.ok.needs c m
    cases c <;> first | exact Bool.false_ne_true | cases this
  have := g.only.marked
  simp only [marked, Bool.and_eq_true, Bool.false_or, Bool.not_eq_true', *] at this
  exact this.1.1.1.1.1.1.2

theorem noBase (e : T.contains .seg = false) : o.rm.bind (·.base) = none := by
  have := g.inRegister (lacks g.only.formed _ _ rfl e)
  revert this
  rcases o.rm with _ | _ | _ | _ | _ <;> first | exact fun _ => rfl | nofun

