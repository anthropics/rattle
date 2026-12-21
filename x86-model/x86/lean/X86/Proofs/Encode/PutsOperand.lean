-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsAddress

/-! Readers of registers. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size} {f : Form} {c : Ctx f} {p q : Pos} {g : RegField}

theorem fitting (c : Ctx f) :
    f.reg.fits c.d c.h ∧ f.rm.register.fits c.d c.h ∧ f.vvvv.fits c.d c.h := by
  have := c.valid
  simp only [Form.valid, Bool.and_eq_true, List.all_cons] at this
  simp only [this, and_self]

theorem low_upper {n} (lt : n < 32) : n % 8 + upper n = n := by simp only [upper, bit3, bit4]; omega

theorem register_lt (r : Reg sz) : (register r).number < 32 := by
  cases r with
  | low r => simp only [register]; split <;> (try split) <;> exact gpr_lt r
  | high r => cases r <;> decide

theorem register_base (r : Reg sz) :
    (RmField.reg (register r)).baseNumber = (register r).number := by
  cases r <;> simp only [register] <;> (repeat' split) <;> rfl

theorem three_lt (v : Bits 3) : v.toNat < 32 := Nat.lt_trans v.isLt (by decide)
theorem ofNat_toNat {n} (v : Bits n) : Bits.ofNat n v.toNat = v := by simp [Bits.toNat]

namespace Reads

/-- ModRM holds the whole operand. -/
theorem rmByte (e : f.rm = .reg g) (lt : g.number < 32) : Reads c DecodeM.modrm p c.m p.sawRm := by
  obtain ⟨-, -, r, n⟩ := c.notMem (by rw [e]; rfl)
  have : .x4 ∉ c.h.setFields := by
    have : bit4 f.rm.indexNumber = 0 := by
      rw [e]; cases g <;> simp [RmField.indexNumber, bit4, RegField.number] at * <;> omega
    simp [Head.setFields, Form.head, this]
  have x := (modrm (c := c) (p := p) (by rw [e]; rfl)).skip this
  obtain ⟨ph, u, i⟩ := p
  have : (Pos.sawRm ⟨ph, u, i⟩).uses = ((Pos.sawModrm ⟨ph, u, i⟩).use .x4).uses := by
    funext g; cases ph <;> cases g <;> first | rfl | exact Bool.or_true _
  simp only [Reads, Ctx.stateWith, Ctx.bytes, this, r, n] at x ⊢
  cases ph <;> exact x

theorem rm_low (c : Ctx f) (e : f.rm = .reg g) : c.m.field 0 3 = g.number % 8 := by
  rw [(c.notMem (by rw [e]; rfl)).2.1, e]; rfl

theorem head_x (e : f.rm = .reg g) (n) (k : (RmField.reg g).indexNumber = n := by rfl) :
    (c.state p).head.x = 8 * bit3 n := by rw [← k, ← e]; rfl

theorem regNumber (e : f.reg = g) (b : f.rm.bare = false) (lt : g.number < 32) :
    Reads c Field.regNumber p g.number p.sawModrm :=
  (modrm b).bind (head.map.to (by subst e; rw [regOf, c.digit]; exact low_upper lt))

theorem rmNumber (e : f.rm = .reg g) (lt : g.number < 32) :
    Reads c Field.rmNumber p (g.number % 8 + upper (RmField.reg g).baseNumber) p.sawRm :=
  (rmByte e lt).bind (head.map.to (by rw [rmOf, rm_low c e, ← e]; rfl))

theorem registerOnly {m : DecodeM α} {a} (e : f.rm = .reg g) (h : Reads c m p.sawModrm a q) :
    Reads c (do DecodeM.require (← DecodeM.isRegister); m) p a q :=
  (isRegister (by rw [e]; rfl)).bind ((require (by rw [e]; rfl)).bind h)

theorem vvvvNumber (e : f.vvvv = g) (lt : g.number < 32) :
    Reads c Field.vvvvNumber p g.number ((p.use .vvvv).use .v4) :=
  consume.bind <| consume.bind <| head.bind <| head.bind <| long.map.to <| by
    have := c.valid
    cases h : c.d.is64Bit <;> simp_all [Form.valid, headValid, Ctx.stateWith, Form.head, bit4] <;>
      omega

theorem gpr {m r} (fit : (Encode.gpr r).fits c.d c.h) (x : Reads c m p (Gpr.number r) q) :
    Reads c (Field.gpr m) p r q :=
  x.bind (dialect.bind ((require fit).bind (pure.to (ofNumber_number r))))

theorem register {m} {r : Reg sz} (fit : (Encode.register r).fits c.d c.h)
    (x : Reads c m p (Encode.register r).number q) : Reads c (Field.register sz m) p r q := by
  cases sz
  · refine x.bind (head.bind ?_)
    rw [show (c.state q).head.rex = c.h.rex from rfl]
    cases h : c.h.rex <;> cases r <;> rename_i r <;> cases r <;>
      first | exact pure | (simp [Encode.register, RegField.fits, Gpr.number, h] at fit)
  all_goals cases r; exact map (gpr fit x)

theorem rm_fits (c : Ctx f) (e : f.rm = .reg g) : g.fits c.d c.h := by
  have := (fitting c).2.1; rwa [e] at this

theorem rmGpr {r} (e : f.rm = .reg (Encode.gpr r)) : Reads c Field.rmGpr p r p.sawRm :=
  gpr (rm_fits c e) ((rmNumber e (gpr_lt r)).to (low_upper (gpr_lt r)))

theorem onlyGpr {r} (e : f.rm = .reg (Encode.gpr r)) :
    Reads c (Field.gpr (Field.registerOnly Field.rmNumber)) p r p.sawRm :=
  gpr (rm_fits c e) (registerOnly e ((rmNumber e (gpr_lt r)).to (low_upper (gpr_lt r))))

theorem vvvvGpr {r} (e : f.vvvv = Encode.gpr r) :
    Reads c Field.vvvvGpr p r ((p.use .vvvv).use .v4) :=
  gpr (e ▸ (fitting c).2.2) (vvvvNumber e (gpr_lt r))

theorem belowEight {m} {v : Bits 3} (x : Reads c m p v.toNat q) :
    Reads c (Field.belowEight m) p v q :=
  have e : v.toNat <ᵇ 8 := ltb_iff.2 v.isLt
  x.bind <| head.bind <| dialect.map.bind <| (require (congrArg (· || _) e)).bind <|
    (yes e pure).bind (pure.to (ofNat_toNat v))

theorem rmBits {v : Bits 3} (e : f.rm = .reg (.plain v.toNat)) :
    Reads c (Field.threeBits 0) p v p.sawRm :=
  (rmByte e (three_lt v)).map.to (BitVec.eq_of_toNat_eq ((rm_low c e).trans
    (Nat.mod_eq_of_lt v.isLt)))

end Reads

theorem form_reg (e : f.operands.reg = some g) : f.reg = g := by rw [Form.reg, e]; rfl
theorem form_rm {x} (e : f.operands.rm = some x) : f.rm = x := by rw [Form.rm, e]; rfl
theorem form_vvvv (e : f.operands.vvvv = some g) : f.vvvv = g := by rw [Form.vvvv, e]; rfl

namespace Puts
variable {m : DecodeM α} {a : α}

theorem ofReg (h : ∀ {f} (c : Ctx f) p, f.reg = g → f.rm.bare = false → Reads c m p a p.sawModrm) :
    Puts regSlots m a (inReg g) := of afterModrm [] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_reg (congrArg (·.reg) k.same)) (k.modrm rfl)

theorem ofRm (h : ∀ {f} (c : Ctx f) p, f.rm = .reg g → Reads c m p a p.sawRm) :
    Puts inRmSlots m a (inRm g) := of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_rm (congrArg (·.rm) k.same))

theorem ofVvvv (h : ∀ {f} (c : Ctx f) p, f.vvvv = g → Reads c m p a ((p.use .vvvv).use .v4)) :
    Puts [.vvvv] m a (inVvvv g) := of id [.v4, .vvvv] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_vvvv (congrArg (·.vvvv) k.same))

theorem ofOpcode (lt : g.number < 32) (h : ∀ {f} (c : Ctx f) p, g.fits c.d c.h →
    Reads c Field.opcodeNumber p g.number p → Reads c m p a p) :
    Puts [.rm, .low, .low8] m a (inOpcode g) := by
  have : ∀ n < 8,
      marked [.rm, .low, .low8] { blank with rm := some (.inOpcode (.plain 0)), low := n } := by
    decide
  refine of id [] ⟨rfl, rfl, this _ (Nat.mod_lt _ (by decide))⟩ rfl fun {f} c p k => ?_
  have e : f.rm = .inOpcode g := form_rm (congrArg (·.rm) k.same)
  have fit := (fitting c).2.1
  refine h c p (by rwa [e] at fit) (Reads.head.bind (Reads.head.map.to ?_))
  have : f.opcode % 8 = 0 := k.low
  have := low_upper lt
  rw [show (c.state p).head.opcode = byte (f.opcode + g.number % 8) from k.opcode, field_byte,
    show (c.state p).head.b = upper g.number from congrArg upper (congrArg (·.baseNumber) e)]
  omega

theorem skipOperand_register : Puts inRmSlots skipOperand () anyRegister := ofRm fun c _ e =>
  ((Reads.rmByte e (by decide)).map.to (b := true) (by simp [c.notMem (by rw [e]; rfl)])).bind .pure

theorem reg {r : Reg sz} : Puts regSlots Field.reg r (Encode.reg r) := ofReg fun c _ e b =>
