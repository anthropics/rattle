-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Select
public import X86.Proofs.Encode.Slots

/-! What each reader finds in the bytes of a form. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {sz : Size}

def Parses (d : Dialect) (h : Head) (t : TupleType) (size : Size16Up) (rest : List Byte)
    (A : ModrmAddress) : Prop :=
  ∀ o u bs, run (addressParser size) ⟨d, h, t, o, u⟩ (rest ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)

/-- A valid form, with its ModRM byte and what follows. -/
structure Ctx (f : Form) where
  d : Dialect
  m : Byte
  rest : List Byte
  found : Option ModrmAddress
  valid : f.valid d
  digit : m.field 3 3 = f.reg.number % 8
  recorded : f.rm.bare = false → ∀ x, f.operands.recorded = some x →
    (f.head d).opcode.zext 3 ++ m = x
  notMem : f.rm.isMemory = false → m.field 6 2 = 3 ∧
    m.field 0 3 = f.rm.register.number % 8 ∧ rest = [] ∧ found = none
  notReg : f.rm.isMemory → m.field 6 2 ≠ 3
  mem : ∀ origin disp sib, f.rm = .mem origin disp sib →
    let size := f.operands.addressSize.getD d.mode.codeSize
    (size ≠ .b16 → sib → m.field 0 3 = 4) ∧ ∃ A, found = some A ∧
      originOf (f.head d).x4 A = origin ∧ A.base = baseOf origin ∧ A.disp = disp ∧
      Parses d { f.head d with modrm := some m } f.variant.tuple size rest A
  vsib : ∀ base index scale disp, f.rm = .vsib base index scale disp → m.field 0 3 = 4 ∧
    found = some ⟨false, base, some (index % 16), scale, disp⟩ ∧
    Parses d { f.head d with modrm := some m } f.variant.tuple .b32 rest
      ⟨false, base, some (index % 16), scale, disp⟩

inductive Phase | start | modrm | address
  deriving DecidableEq

structure Pos where
  phase : Phase
  used : List PrefixField
  imm : List Byte

def Pos.sawModrm (p : Pos) : Pos :=
  { p with phase := if p.phase = .address then .address else .modrm }
def Pos.sawRm (p : Pos) : Pos := { p with phase := .address }
def Pos.use (p : Pos) (g : PrefixField) : Pos := { p with used := g :: p.used }
def Pos.uses (p : Pos) (g : PrefixField) : Bool :=
  p.used.contains g || p.phase == .address && g == .x4

variable {f : Form} {c : Ctx f} {p q r : Pos}

abbrev Ctx.h (c : Ctx f) : Head := f.head c.d

def Ctx.stateWith (c : Ctx f) (t : TupleType) (p : Pos) : DecodeState :=
  ⟨c.d, { c.h with modrm := if p.phase = .start then none else some c.m }, t,
    if p.phase = .address then c.found else none, c.h.setFields.filter (!p.uses ·)⟩

abbrev Ctx.state (c : Ctx f) : Pos → DecodeState := c.stateWith f.variant.tuple

def Ctx.bytes (c : Ctx f) (p : Pos) : List Byte :=
  byteIf (p.phase == .start && !f.rm.bare) c.m ++
    (if p.phase = .address then [] else c.rest) ++ p.imm

def Reads (c : Ctx f) (m : DecodeM α) (p : Pos) (a : α) (q : Pos) : Prop :=
  run m (c.state p) (c.bytes p) = some ((a, c.state q), c.bytes q)

theorem modrm_any {t} (e : f.rm.bare = false) : run modrm (c.stateWith t p) (c.bytes p) =
    some ((c.m, c.stateWith t p.sawModrm), c.bytes p.sawModrm) := by
  obtain ⟨ph, u, i⟩ := p
  cases ph <;> simp [modrm, Ctx.stateWith, Ctx.bytes, Pos.sawModrm, run_bind, run_head, run_pure,
    byteIf, e, run_parse, Parser.feed_byte, changeHead, run_change, Pos.uses] <;> rfl

namespace Reads

theorem bind {m : DecodeM α} {k : α → DecodeM β} {a b} (x : Reads c m p a q)
    (y : Reads c (k a) q b r) :
    Reads c (m >>= k) p b r := by simp only [Reads] at *; simp [run_bind, x, y]
theorem pure {a : α} : Reads c (Pure.pure a) p a p := run_pure a
theorem map {m : DecodeM α} {g : α → β} {a} (x : Reads c m p a q) :
    Reads c (do return g (← m)) p (g a) q := x.bind pure
theorem to {m : DecodeM α} {a b} (x : Reads c m p a q) (e : a = b) : Reads c m p b q := e ▸ x
theorem head : Reads c DecodeM.head p (c.state p).head p := run_head
theorem state : Reads c DecodeM.state p (c.state p) p := run_state
theorem long : Reads c in64BitMode p c.d.is64Bit p := run_long
theorem dialect : Reads c DecodeM.dialect p c.d p := run_dialect
theorem require {b} (e : b = true) : Reads c (DecodeM.require b) p () p := e ▸ pure
theorem yes {b : Bool} {x y : DecodeM α} {a} (e : b = true) (h : Reads c x p a q) :
    Reads c (if b then x else y) p a q := by simp [e, h]
theorem no {b : Bool} {x y : DecodeM α} {a} (e : b = false) (h : Reads c y p a q) :
    Reads c (if b then x else y) p a q := by simp [e, h]
theorem modrm (e : f.rm.bare = false) : Reads c DecodeM.modrm p c.m p.sawModrm :=
  modrm_any e

theorem consume {g} : Reads c (DecodeM.consume g) p () (p.use g) := by
  simp only [Reads, DecodeM.consume, run_change, Ctx.state, Ctx.stateWith, List.filter_filter]
  have : (fun a => a != g && !p.uses a) = fun a => !(p.use g).uses a := by
    funext x; simp [Pos.uses, Pos.use, bne, Bool.and_assoc]; rfl
  rw [this]; rfl

/-- A field that is clear counts as used. -/
theorem skip {m : DecodeM α} {a g} (x : Reads c m p a q) (e : g ∉ c.h.setFields) :
    Reads c m p a (q.use g) := by
  have : c.state (q.use g) = c.state q := by
    simp only [Ctx.state, Ctx.stateWith, Pos.use]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have : x ≠ g := fun h => e (h ▸ hx)
    simp [Pos.uses, this]
  rw [Reads, this]; exact x

end Reads

/-- The constant comes next. -/
abbrev Ready (f : Form) (p : Pos) : Prop := (p.phase == .address || f.rm.bare) = true

theorem ready (e : Ready f p) : c.bytes p = p.imm := by
  simp only [Ready, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with e | e
  · simp [Ctx.bytes, e, byteIf]
  · simp [Ctx.bytes, e, byteIf, c.notMem (by simp_all [RmField.bare])]

/-- Only the size decides 66 and W. -/
def plainSize (map : Nat) (v : Variant) : Bool :=
  (v.encoding == .legacy || map == 4) && prefixIn v.conditions != .p66 && !v.conditions.any setsW

def longOnly (v : Variant) : Bool := v.conditions.contains .only64 && !v.conditions.any setsW

def setBy (o : Operands) : PrefixField → Bool
  | .lock => o.lock
  | .x4 => false
  | .vvvv => o.vvvv.isSome
  | .v4 => o.vvvv.isSome || o.rm.any (·.vectorIndex.isSome)
  | .aaa => o.mask.isSome
  | .z => o.zeroing
  | .evexB => o.broadcast || o.rounding.isSome
  | .nd => o.nd

theorem form_base : f.rm.base = f.operands.rm.bind (·.base) := by
  unfold Form.rm
  cases f.operands.rm; rotate_left; · rfl
  cases e : f.variant.conditions.findSome? rmBits; · rfl
  obtain ⟨x, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases x <;> cases e <;> rfl

/-- The form holds `o` in the fields of `T`, and suits the marks. -/
structure Carries (c : Ctx f) (T : Slots) (o : Operands) : Prop where
  same : fields T f.operands = fields T o
  needs : ∀ n ∈ o.needs, f.grants c.d n
  modrm : T.contains .modrm → f.rm.bare = false
  size : T.contains .size → plainSize (mapOf f.opcodeKey) f.variant
  low : f.opcode % align T = 0
  rep : T.contains .rep → f.variant.encoding = .legacy
  noLength : T.contains .noLength → f.lengthBits = 0#2
  vsib : T.contains .vsib → f.operands.vvvv = none ∨ f.variant.encoding ≠ .evex
  long : T.contains .long → longOnly f.variant
  seg : o.seg.isSome → f.rm.base = o.rm.bind (·.base)

structure Passes (T : Slots) (o : Operands) (p q : Pos) (rest : List Byte) : Prop where
  imm : q.imm = rest
  uses : ∀ g, (p.uses g || setBy o g) → q.uses g
  phase : (p.phase == .address || T.contains .operand) → q.phase = .address

/-- In a form that holds `o`, the reader finds a value of which `P` holds. -/
def Finds (T : Slots) (m : DecodeM α) (P : α → Prop) (o : Operands) : Prop :=
  ∀ f (c : Ctx f) p rest,
    Carries c T o → (T.contains .immFirst → Ready f p) → p.imm = o.imm ++ rest →
    ∃ a q, P a ∧ Reads c m p a q ∧ Passes T o p q rest
