-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsValue

/-! What the readers of single fields yield. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α : Type} {sz : Size} {w : Seen} {T U V : Slots}

theorem Arrives.address {R p o n} {a : α} (r : R a o) (g : Gives w T o n)
    (e : T.contains .operand) : Arrives w T R p a (p.sawRm n) :=
  ⟨_, _, r, g.1, g.2, Nat.le_refl _, fun _ _ => nofun, fun _ c => (nomatch c.symm.trans e),
    fun _ => rfl⟩

theorem Arrives.constant {R p o n} {a : α} (r : R a o) (g : Gives w immSlots o n) :
    Arrives w immSlots R p a (p.sawImm n) :=
  ⟨_, _, r, g.1, g.2, Nat.le_refl _, nofun, nofun, by
    obtain ⟨st, _⟩ := p; cases st <;> first | exact id | nofun⟩

theorem Gives.long (e : w.d.is64Bit) : Gives w sizeSlots (Encode.needing (.holds .only64)) 0 :=
  (need (c := .holds .only64) ⟨rfl, e⟩ rfl).up rfl

theorem Gives.short {o n} (g : Gives w T o n) (e : w.d.is64Bit = false) :
    Gives w T ((Encode.needing (.holds .not64)).merge o) n := g.needing ⟨rfl, congrArg (!·) e⟩ rfl

theorem Gives.needUnless {b c} (k : b = false → Gives w [] (Encode.needing c) 0) :
    Gives w [] (if b then Encode.blank else Encode.needing c) 0 := by
  cases b; exact k rfl; exact blank

theorem Gives.usual (e : w.d.is64Bit) : Gives w sizeSlots (opSize .b32) 0 :=
  .size (by revert e; unfold Dialect.is64Bit; cases w.d.mode <;> nofun)

namespace Yields
variable {p : Spot}

/-- Size 64 counts as 32. -/
theorem twoSizes {Q} (a : Gives w sizeSlots (Encode.opSize .b16) 0 → Q .b16 p)
    (b : Gives w sizeSlots (Encode.opSize .b32) 0 → Q .b32 p ∧ Q .b64 p) :
    Yields w DecodeM.opSize p Q := opSize a (fun g => (b g).1) fun e _ => (b (.usual e)).2

theorem stackOpSize {Q} (k : ∀ s, Gives w sizeSlots (Encode.stackOpSize s) 0 → Q s p) :
    Yields w DecodeM.stackOpSize p Q := by
  refine bind (opSize (fun g => ?_) (fun g => ?_) fun g _ => ?_) <;> refine map (long ?_) <;>
    cases e : w.d.is64Bit
  · exact k .b16 g
  · exact k .b16 g
  · exact k .b32 (g.short e)
  · exact k .b64 (.long e)
  · exact k .b64 (.long g)
  · exact k .b64 (.long g)

theorem opSizeOrByte {Q} (a : w.h.opcode.bit 0 = false → Gives w byteSlots blank 0 → Q .b8 p)
    (b : Gives w [.low, .low2] { blank with low := 1 } 0 →
      Yields w DecodeM.opSize p fun s => Q s.size) : Yields w DecodeM.opSizeOrByte p Q :=
  have g := Gives.lowBit (w := w)
  bind (head fun _ => ite (b := w.h.opcode.bit 0) (fun e => map (b (by rwa [e] at g)))
    fun e => bind (require fun _ => pure (a e (.up (by rwa [e] at g) rfl))))

end Yields

theorem length_code : ∀ n < 3, ([Length.v128, .v256].getD n .v512).code = n := by decide
theorem vex_code : ∀ n < 2, (if n == 0 then VexLength.v128 else .v256).length.code = n := by decide
theorem legacy_code : ∀ b : Byte, predicateCode (.ofByte (b &&& 7#8)) <ᵇ 8 := by decide

theorem guard_code : ∀ n < 16, sourceCode
    ((List.lookup n [(10, .always), (11, .never)]).getD (.cond (Field.condOf n))) = some n := by
  decide

theorem guard_bits : ∀ n < 32, ∀ a : Bits 3,
    let v := ~~~Bits.ofNat 5 n
    let code := 8 * v.field 4 1 + a.toNat
    code < 16 ∧ Bits.ofNat 3 code = a ∧ 31 - (16 * (code / 8) +
      (8 * flag (v.bit 3) + 4 * flag (v.bit 2) + 2 * flag (v.bit 1) + flag (v.bit 0))) = n := by
  decide

theorem is4_bits : ∀ (b : Byte) (long : Bool),
    let n := (Bits.ofNat 5 (if long then b.field 4 4 else b.field 4 4 % 8)).toNat
    n <ᵇ 16 ∧ ((n <ᵇ 8) = false → long) := by decide

theorem locked_control : ∀ n < 8, ∀ c, List.lookup (n + 8)
    [(0, ControlReg.cr0), (2, .cr2), (3, .cr3), (4, .cr4), (8, .cr8)] = some c → c = .cr8 := by
  intro n _ c e
  cases n <;> cases e; rfl

theorem Gives.controlReg {n c} (x : Within n w.h.r) (e : List.lookup n
    [(0, ControlReg.cr0), (2, .cr2), (3, .cr3), (4, .cr4), (8, .cr8)] = some c) :
    Gives w regSlots (controlReg c) 0 := by
  simp only [List.lookup] at e
  repeat' split at e
  all_goals cases e
  all_goals exact .reg ⟨rfl, eq_of_beq ‹_› ▸ x⟩

namespace Gets
variable {R : α → Operands → Prop} {x y : DecodeM α}

theorem give {a o} (r : R a o) (g : Gives w T o 0) (e : T.contains .operand = false) :
    Gets w T (Pure.pure a) R := ⟨fun _ _ => .pure (.same r g e)⟩

theorem require {b} (h : b = true → Gets w T x R) : Gets w T (do DecodeM.require b; x) R :=
  ⟨fun p a => .bind (.require fun e => (h e).out p a)⟩

theorem consume {f} (h : Gets w T x R) : Gets w T (do DecodeM.consume f; x) R :=
  ⟨fun p a => .bind (.consume (h.out p a))⟩

theorem peek {k} (h : Gets w T (k w.m) R) (e : T.contains .modrm) :
    Gets w T (DecodeM.modrm >>= k) R := ⟨fun p a => .bind (.peek (a.modrm e) (h.out p a))⟩

theorem ifNd {k} (yes : Gives w [.nd] nd 0 → Gets w T (k true) R) (no : Gets w T (k false) R) :
    Gets w T (Field.nd >>= k) R := ⟨fun p a => .bind (.nd (fun g => (yes g).out p a) (no.out p a))⟩

theorem ifNf {k} (yes : Gives w [.mask] nf 0 → Gets w T (k true) R) (no : Gets w T (k false) R) :
    Gets w T (Field.nf >>= k) R := ⟨fun p a => .bind (.nf (fun g => (yes g).out p a) (no.out p a))⟩

theorem ifRounds {meaning k} (yes : Rounds w → ∀ x, Gets w T (k (meaning x)) R)
    (no : Gets w T (k .mxcsr) R) (e : T.contains .modrm) :
    Gets w T (Field.embedded meaning >>= k) R :=
  ⟨fun p a => .bind (.embedded (a.modrm e) (fun r x => (yes r x).out p a) (no.out p a))⟩

theorem ifMmx (a : Gets w T x fun a o => R a ((needing .mmx).merge o))
    (b : Gets w U y fun a o => R a ((needing .notMmx).merge o))
    (k : widens (some .legacy) T (.split :: U)) :
    Gets w (.split :: U) (do if ← Field.isMmx then x else y) R :=
  ⟨fun p c => .bind (.bind (.head fun _ => .map (.head fun _ => .ite (b := isMmx w.h)
    (fun e => (widenIn (add (.need (c := .mmx) e rfl) (a.mono fun _ _ x => ⟨x, fun _ => rfl⟩) rfl)
      (the (eq_of_beq (Bool.and_eq_true_iff.1 e).1)) k).out p c)
    fun e => (add (.notMmx e) b rfl).out p c)))⟩

theorem noRounding (h : Gives w [] (needing .noRounding) 0 → Gets w T x R) :
    Gets w (.modrm :: T) (do DecodeM.require (!(← DecodeM.hasEmbeddedRounding)); x) R :=
  ⟨fun p a => .bind (.hasEmbeddedRounding (fun _ => a.modrm rfl) (.bind (.require fun e =>
    (add (T := [.modrm]) (Gives.blank.up rfl) ((h (.need (fun c => by simp [c] at e) rfl)).mono
      fun _ _ r => blank_merge.symm ▸ r) rfl).out p a)))⟩

/-- The length is ignored. -/
theorem anyLength {k} (h : ∀ l, Gets w T (k l) R) (e : T.contains .modrm) :
    Gets w T (DecodeM.length >>= k) R :=
  ⟨fun p a => .bind (.map (.lengthCode (fun _ => a.modrm e) ((h _).out p a)))⟩

theorem anyByte {R} (f : Byte → Byte) (k : ∀ b, R b (imm8 (f b))) : Gets w immSlots Field.imm8 R :=
  ⟨fun _ _ => .imm8 fun b => .constant (k b) .unsigned⟩

theorem control {d n R} (k : ∀ b, ∃ c, R b (imm8 c)) : Gets w immSlots (Field.controlByte d n) R :=
  ⟨fun _ _ => .controlByte fun b => (k b).elim fun _ r => .constant r .unsigned⟩

theorem memory {R} {b sib} (l : ∀ s g x d, Only T (Gives.addressed s g (.mem x d sib) b))
    (k : ∀ a : Address, R a (Gives.addressed a.addressSize a.seg (.mem a.origin a.disp sib) b))
    (c : T.contains .broadcast → b = (w.h.evexB && (DecodeM.broadcastBytes w.v.tuple).isSome))
    (s : sib = true → w.m.field 0 3 = 4)
    (e : T.contains .rm ∧ T.contains .modrm ∧ T.contains .operand ∧ align T = 1) :
    Gets w T DecodeM.mem R :=
  ⟨fun _ a => .mem (a.early e.1 e.2.1) fun _ _ _ x =>
    .address (k _) ⟨l .., Gives.address rfl (x _ s) c e.2.2.2⟩ e.2.2.1⟩

theorem memOrBroadcast {f g} (a : ∀ x, R (f x) (mem x)) (b : ∀ x, R (g x) (broadcast x)) :
    Gets w (.broadcast :: memSlots) (Field.memOrBroadcast f g) R :=
  have l b s g x d : Only (.broadcast :: memSlots) (Gives.addressed s g (.mem x d false) b) := by
    cases s <;> exact ⟨rfl, rfl, rfl⟩
  ⟨fun p c => .bind (.state fun _ _ _ => .ite
    (fun e => (consume (map (memory (l true) b (fun _ => e.symm) nofun (by decide)))).out p c)
    fun e => (map (memory (l false) (fun ⟨_, _, _, s⟩ => by cases s <;> exact a _)
      (fun _ => e.symm) nofun (by decide))).out p c)⟩

theorem skipping {R o} (k : R () o) (g : Gives w T o 0)
    (e : T.contains .rm ∧ T.contains .modrm ∧ T.contains .operand) :
    Gets w T DecodeM.skipOperand R :=
  ⟨fun _ a => .isRegister (a.modrm e.2.1) (fun _ => .pure (.saw k g)) fun _ =>
    .map (.mem (a.early e.1 e.2.1).saw fun _ _ _ _ =>
      ⟨_, _, k, g.1, g.2, Nat.le_add_right .., fun _ _ => nofun,
        fun _ c => (nomatch c.symm.trans e.2.2), fun _ => rfl⟩)⟩

theorem skipOperand_register {R} (k : R () anyRegister) :
    Gets w (.loose :: inRmSlots) DecodeM.skipOperand R := skipping k .anyRegister (by decide)
theorem skipOperand_memory {R} (k : R () anyMemory) :
    Gets w (.loose :: memSlots) DecodeM.skipOperand R := skipping k .anyMemory (by decide)

theorem modrm {R} (k : ∀ b, R b anyRegister) : Gets w (.loose :: inRmSlots) DecodeM.modrm R :=
  ⟨fun _ a => .modrm (a.modrm rfl) (.saw (k _) .anyRegister)⟩

theorem checkModrm {d} {b : Byte → Bool} (h : Gets w T x R) (e : T.contains .modrm) :
    Gets w T (do DecodeM.mayRejectUnless d (b (← DecodeM.modrm)); x) R :=
  ⟨fun p a => .bind (.peek (a.modrm e) (.bind (.mayRejectUnless fun _ => h.out p a)))⟩

theorem twoSizes {R} (a : R .b16 (opSize .b16)) (b : R .b32 (opSize .b32))
    (c : R .b64 (opSize .b32)) : Gets w sizeSlots DecodeM.opSize R :=
  ⟨fun _ _ => .twoSizes (.same a · rfl) fun g => ⟨.same b g rfl, .same c g rfl⟩⟩

theorem controlReg {R} (a : ∀ c, R c (Encode.controlReg c)) (b : R .cr8 (lockedControlReg .cr8)) :
    Gets w (.lock :: regSlots) Decode.controlReg R :=
  ⟨fun _ l => .bind (.bind (.head fun _ => .bind (.has (.ite
    (fun e => .bind (.consume (.bind (.head fun _ => .bind (.mayRejectUnless fun _ =>
      .map (.peek (l.modrm rfl) (.orInvalid fun c k => locked_control _ (field_lt ..) c k ▸
        have e := Bool.and_eq_true_iff.1 e
        .same b (((Gives.lock (x := .locked) fun _ => e.1).merge (.reg (.small (Nat.succ_pos 7)))
          rfl).needing (c := .holds (.has _)) ⟨rfl, e.2⟩ rfl) rfl)))))))
    fun _ => .regNumber (l.modrm rfl) fun _ x => .orInvalid fun c k =>
      .same (a c) ((Gives.controlReg x k).up rfl) rfl))))⟩

theorem checkComxLength {R} (k : R () blank) : Gets w [] Decode.checkComxLength R :=
  ⟨fun _ _ => .bind (.head fun _ => .mayRejectUnless fun _ => .same k .blank rfl)⟩
theorem checkMsrImmW {R} (k : R () blank) : Gets w [] Decode.checkMsrImmW R :=
  head fun _ => head fun _ => require fun _ =>
    ⟨fun _ _ => .bind (.head fun _ => .mayRejectUnless fun _ => .same k .blank rfl)⟩
theorem zeroUpper {R} (k : R .vzeroupper blank) : Gets w [] Decode.zeroUpper R :=
  ⟨fun _ _ => .bind (.head fun _ => .bind (.long (.ite (fun _ => .bind .amdMayIgnore)
    fun _ => .pure (.same k .blank rfl))))⟩

theorem getmantOp {R} (k : ∀ a b c, R (.getmant a b c) (Encode.getmantOp a b c)) :
    Gets w immSlots Decode.getmantOp R := map (control fun _ => ⟨_, k ..⟩)
theorem rangeOp {R} (k : ∀ a b, R (.range a b) (Encode.rangeOp a b)) :
    Gets w immSlots Decode.rangeOp R := map (control fun _ => ⟨_, k ..⟩)
theorem minmaxOp {R} (k : ∀ a b c, R (.minmax a b c) (Encode.minmaxOp a b c)) :
    Gets w immSlots Decode.minmaxOp R := map (control fun _ => ⟨_, k ..⟩)
theorem strControl {l x y R} (a : ∀ c g p, R ⟨c, l, g, p, x⟩ (Encode.strControl ⟨c, l, g, p, x⟩))
    (b : ∀ c g p, R ⟨c, l, g, p, y⟩ (Encode.strControl ⟨c, l, g, p, y⟩)) :
    Gets w immSlots (Decode.strControl l x y) R :=
  have k (e : Bool) c g p : R ⟨c, l, g, p, if e then y else x⟩
      (Encode.strControl ⟨c, l, g, p, if e then y else x⟩) := by cases e; exact a ..; exact b ..
  map (anyByte _ fun _ => k ..)

/-- For XCHG, where the number selects the form. -/
theorem Row.numbered {R}
    (k : ∀ r, (register r).number = w.h.opcode.field 0 3 + w.h.b → R r (Encode.opcodeReg r)) :
    Gets w opcodeSlots (Field.opcodeReg (sz := sz)) R :=
  ⟨fun _ _ => .register (.opcodeNumber ⟨(joined _ _ w.parsed.tidy.b).1, fun g e f =>
    .same (k g e) (.inOpcode f e) rfl⟩)⟩

theorem sized {R} (a : w.h.opcode.bit 0 = false → R .b8 blank)
    (k : ∀ s : Size16Up, R s.size (Encode.opSizeOrByte s.size)) :
    Gets w byteSlots DecodeM.opSizeOrByte R :=
  ⟨fun _ _ => .opSizeOrByte (fun e g => .same (a e) g rfl) fun l => .opSize
    (fun g => .same (k .b16) (g.merge l rfl) rfl) (fun g => .same (k .b32) (g.merge l rfl) rfl)
    fun a b => .same (k .b64) (((Gives.wide a b).merge l rfl).up rfl) rfl⟩

end Gets

namespace Undoes

theorem opSize : Undoes w sizeSlots DecodeM.opSize Encode.opSize :=
  ⟨⟨fun _ _ => .opSize (.same rfl · rfl) (.same rfl · rfl)
    fun a b => .same rfl ((Gives.wide a b).up rfl) rfl⟩⟩
theorem opSize16or32 : Undoes w sizeSlots Field.opSize16or32 Encode.opSize16or32 :=
  ⟨.map (.twoSizes rfl rfl rfl)⟩
theorem x87Layout : Undoes w sizeSlots Decode.x87Layout Encode.x87Layout :=
  ⟨.map (.twoSizes rfl rfl rfl)⟩
theorem stackOpSize : Undoes w sizeSlots DecodeM.stackOpSize Encode.stackOpSize :=
  ⟨⟨fun _ _ => .stackOpSize fun _ g => .same rfl g rfl⟩⟩

theorem branchOpSize : Undoes w sizeSlots DecodeM.branchOpSize Encode.branchOpSize :=
  ⟨⟨fun _ _ => .bind (.long (.bind (.amd (.ite
    (fun e => .pure (.same rfl (.long (Bool.and_eq_true_iff.1 e).1) rfl))
    fun e => .stackOpSize fun
      | .b16, g => .same rfl (g.needing (c := .either .not64 .amd)
        ⟨rfl, rfl, by revert e; simp only [test]; cases w.d.is64Bit <;> simp⟩ rfl) rfl
      | .b32, g | .b64, g => .same rfl g rfl))))⟩⟩

theorem tableOpSize : Undoes w sizeSlots DecodeM.tableOpSize Encode.tableOpSize :=
  ⟨⟨fun _ _ => .bind (.long (.ite (fun e => .pure (.same rfl (.long e) rfl)) fun e => .opSize
    (fun g => .same rfl (g.short e) rfl) (fun g => .same rfl (g.short e) rfl)
    fun g _ => .same rfl (.long g) rfl))⟩⟩

theorem modeSize : Undoes w [] Decode.modeSize Encode.modeSize :=
  ⟨⟨fun _ _ => .map (.long (by
    cases e : w.d.is64Bit
