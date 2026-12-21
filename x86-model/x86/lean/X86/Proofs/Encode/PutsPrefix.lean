



































































      (Reads.hasRounding (c := c) (p := p)).to (b := false) (congrArg (·.rounding.isSome) k.same)
      (Reads.maskField (k := w) (congrArg (·.mask) k.same)).bind Reads.pure.map
      Bool.and_eq_true] at v
      exact yes h ((isRegister (by simp [RmField.bare, this])).to (by rw [register_only this]; rfl))
      exact yes h ((isRegister (by simp [RmField.bare, this])).to (by rw [this]; rfl))
      fun a => afterLength_keeps (by rw [afterLength_keeps a]; rfl)⟩⟩
      Mode.is64Bit, Mode.codeSize]
      p.imm⟩ := by
      Reads c m p a ⟨afterLength f p.phase, gs ++ p.used, p.imm⟩) : Puts T m a o :=
      Reads.head.bind (.yes (congrArg (!·) e) .pure)
      rw [e] at this; rw [eq_of_beq this]
      show _ % 2 ^ 4 = condCode x by omega]
      show c.d.is64Bit = false from off k.first]; rfl
      show c.d.is64Bit from k.first]; rfl
      show f.operands.rep = some r from congrArg (·.rep) k.same]
      show f.operands.rounding = some (.static r) from congrArg (·.rounding) k.same] at this
      ⟨congrArg (·.w) k.same, off (Bool.and_eq_true_iff.1 (k.long rfl)).2⟩
      ⟨k.first, Bool.or_eq_true_iff.2 (.inl (congrArg (·.w) k.same))⟩)).map
    ((Reads.long.bind Reads.head.map).to (Bool.and_eq_true_iff.2
    ((Reads.long.bind Reads.head.map).to (off k.first)).map
    (addressSizeOf c.d (f.operands.addressSize.any (· != c.d.mode.codeSize))) p := run_addressSize
    (e : [Slot.size, .w, .low].all T.contains := by rfl) :
    (e : [Slot.size, .w, .low].all T.contains := by rfl) : Reads c DecodeM.opSizeOrByte p sz p := by
    (if f.operands.rounding.isSome then 2 else f.length.code)
    (if f.operands.rounding.isSome then g (.ofBits f.lengthBits) else .mxcsr)
    (if f.rm.base == some .rsp || f.rm.base == some .rbp then .ss else .ds) = s := by
    (l : T.contains .low := by rfl) : (c.state p).head.opcode.bit 0 = b := by
    (n : T.contains .operand = false) (h : ∀ {f} (c : Ctx f) p, Carries c T o →
    (Reads.require (congrArg (!·.zeroing) k.same)).bind (.maskField (congrArg (·.mask) k.same))
    (w : T.contains .w := by rfl) : c.h.w = o.w ∧
    (w : T.contains .w := by rfl) : Reads c DecodeM.opSize p (sizeIn c.d.mode o) p :=
    (·.reg.number)) : Reads c Field.maskField p k (p.use .aaa) := by
    .no (congrArg (·.mask.getD 0#3 == 4#3) k.same) .pure
    .no (congrArg (·.zeroing) k.same) (Reads.maskField (k := none) (congrArg (·.mask) k.same)).map
    .no (congrArg (·.zeroing) k.same) (Reads.maskField (k := w) (congrArg (·.mask) k.same)).map
    .yes (congrArg (·.mask.getD 0#3 == 4#3) k.same) <|
    .yes (congrArg (·.zeroing) k.same) <| Reads.consume.bind <|
    addressSizeOf c.d (s != c.d.mode.codeSize) = s := by
    Bool.and_eq_true] at this
    Bool.and_eq_true] at this
    Bool.and_eq_true] at v
    c.h.opcode = byte (f.opcode + o.low) := by
    c.h.prefix66 = o.size.any fun s => (s == .b16) != (c.d.mode.codeSize == .b16) := by
    cases e : c.d.is64Bit <;> simp_all [Form.valid, headValid, Ctx.stateWith, Ctx.h]; omega) .pure
    cases r <;> exact this
    cases s : f.operands.seg <;> cases t : f.segOverride <;> simp_all <;> split <;> rfl
    cases x <;> rfl
    exact .no (by grind) (Carries.stack (s := .b16) { k with needs := nofun })
    exact address_read k.needs
    f.grants c.d (o.needs.headD .mmx) := k.needs _ e
    f.rm.isMemory ∧ (broadcastBytes f.variant.tuple).isSome := by
    f.rm.isRegister ∧ f.operands.length.all (· == .v512) := by
    have : condCode x < 16 := by cases x <;> decide
    have : f.opcode % 16 = 0 := k.low
    have : f.operands.seg = none → f.segOverride = none := fun e => by rw [Form.segOverride, e]; rfl
    have := c.valid
    have := Reads.embedded (c := c) (p := p) (g := .static)
    have := Reads.embedded (c := c) (p := p) (g := fun _ => .sae)
    have := Reads.embedded (c := c) (p := p) (g := g)
    have := seg_read (c := c) (congrArg (·.seg) k.same)
    have e (p) :=
    have e : c.h.w = false := Bool.or_eq_false_iff.2
    have e : f.operands.length = some l := congrArg (·.length) k.same
    have v := c.valid
    have v := v.1.1.2
    Puts [.size, .w, .low, .even] DecodeM.opSizeOrByte .b8 (Encode.opSizeOrByte .b8) :=
    Puts [.size, .w, .low, .low2] DecodeM.opSizeOrByte sz (Encode.opSizeOrByte sz) := by
    Puts [.size, .w, .low, .odd] DecodeM.opSizeOrByte sz (Encode.opSizeOrByte sz) := by
    Reads c DecodeM.opSizeOrByte p .b8 p := by
    Reads c DecodeM.stackOpSize p s p := by
    Reads c m p a p := by
    Reads.dialect.map.bind <| (Reads.require k.first).bind <| Reads.consume.map
    Reads.dialect.map.bind <| (Reads.require k.first).bind <| Reads.consume.map
    Reads.hasRounding.to (Option.isSome_eq_false_iff.2 k.first)
    Reads.head.bind (.yes (congrArg (· == 0#2) (k.noLength rfl)) .pure)
    Reads.head.bind (Reads.head.map.map.to ?_)
    Reads.head.bind <| Reads.head.bind <| (Reads.require (congrArg (!· || _) e)).bind <|
    Reads.long.bind (.no (off k.first) (k.opSize.to (size_b16 _)))
    Reads.long.bind (.no (off k.first) (k.opSize.to (size_b32 _)))
    Reads.long.bind (Reads.dialect.map.bind ?_)
    rw [Form.lengthBits,
    rw [Form.lengthBits, k]; cases f.length <;> rfl
    rw [show (c.state _).head.lock = (l == .locked) from congrArg (·.lock) k.same]; cases l <;> rfl
    rw [show (c.state _).head.opcode = byte (f.opcode + condCode x) from k.opcode, field_byte,
    rw [show f.operands.addressSize = some _ from congrArg (·.addressSize) k.same]
    rwa [k.seg rfl] at this
    rwa [show f.operands.rounding = none from congrArg (·.rounding) k.same] at this
    rwa [show f.operands.rounding = some .sae from congrArg (·.rounding) k.same] at this
    show f.lengthBits.toNat = f.length.code
    simp [Ctx.stateWith, Form.head, k.rep rfl,
    simp only [Ctx.stateWith, Form.head, e] at v ⊢
    simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    simp_all [addressSizeOf, addressSize, needing, Form.grants, Form.meets, Dialect.is64Bit,
    sizeIn m (opSize .b64) = .b64 ∧ sizeIn m blank = .b32 := by
    split
    · exact .pure
    · exact k.stack
    · have := (broadcasts c (by simpa [k] using h)).1
    · have := (rounds c k).1
    · have := (rounds c ‹_›).2
    · rw [Form.length, e]; rfl
    ⟨_, _, rfl, .bind (e p) (.bind .pure (.bind (e _) .pure)),
    ⟨_, _, trivial, Reads.long.bind (.no (off k.first) k.opSize), by simp⟩⟩
    ⟨afterLength f p.phase, (if f.operands.rounding.isSome then [.evexB] else []) ++ p.used,
    ⟨afterLength f p.phase, p.used, p.imm⟩ := by
    ⟨afterLength f p.phase, p.used, p.imm⟩ := by
  .now (by rw [sizeIn, ← (k.sized s w).1, ← (k.sized s w).2]; rfl)
  .other (Puts.length (l := .v128))
  .other (Puts.vexLength (l := .v128))
  all_goals exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.wide rfl
  all_goals exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.wide rfl
  all_goals refine Reads.head.bind (.yes (k.bit rfl a e.2.2.1) ((k.opSize e.1 e.2.1).map.to ?_))
  cases b; exact impossible rfl; exact pure rfl
  cases f.operands.rounding.isSome
  cases h : f.operands.broadcast || f.operands.rounding.isSome
  cases k : f.operands.rounding
  cases m <;> first | exact ⟨rfl, rfl⟩ | cases e
  cases ph <;> first | cases e; done | simp [afterLength, afterModrm]
  cases r : f.operands.rounding <;> simp_all
  cases s
  cases s <;> cases e : c.d.mode <;>
  cases s <;> exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.stack
  cases s <;> exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} _ _ k => Reads.addressSize.to <| by
  cases s <;> exact ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun _ _ k => ⟨_, _, trivial, k.opSize, by simp⟩⟩
  cases s <;> refine of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
  cases sz; · cases k
  cases sz; · cases n
  cases sz; · exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.byte
  cases t <;> refine of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k =>
  cases x <;> first | rfl | cases e
  else .b32
  else if (m.codeSize == .b16) != o.size.any fun s => (s == .b16) != (m.codeSize == .b16) then .b16
  exact (congrArg (·.bit 0) (k.opcode l)).trans (bit_byte (b := b) (by omega))
  exact Bool.or_eq_true_iff.2 (.inr (congrArg (!·) (k.sized e.1 e.2.1).2))
  have := a ▸ k.low
  have := c.valid
  have := c.valid
  have := flag_lt b
  have := k.size s
  have := keep_same.1 (congrArg (·.size) k.same) s
  have := keep_same.1 (congrArg (·.w) k.same) w
  have v := c.valid
  have v := v.1.1.2
  if f.operands.broadcast || f.operands.rounding.isSome then afterModrm ph else ph
  if m.is64Bit && o.w then .b64
  lengthCode.map.to (by cases l <;> rfl)
  lengthCode.map.to (by cases l <;> rfl)
  of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  of id [.lock] ⟨rfl, rfl, rfl⟩ rfl fun c _ k => Reads.consume.bind <| Reads.head.map.to <| by
  of id [.nd] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <| .yes (congrArg (·.nd) k.same) <|
  of id [] .blank rfl fun c _ _ => Reads.head.bind <| Reads.long.bind <| .no (by
  of id [] ⟨rfl, rfl, by cases x <;> rfl⟩ rfl fun {f} c _ k => Reads.head.map.to <| by
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.byte
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <| .no (congrArg (·.nd) k.same) .pure
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.map.to (eq_of_beq k.first)
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k => Reads.head.map.to <| by
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => Reads.head.map.to <| by
  of id [g] .blank (by cases g <;> rfl) fun _ _ _ => .consume
  rcases k with _ | k; rfl; cases k <;> rfl
  refine consume.bind (head.map.to ?_)
  refine hasRounding.bind ?_
  refine hasRounding.bind ?_
  refine head.bind ?_
  refine k.opSize.bind (Reads.long.map.to ?_)
  refine Reads.head.bind (.no (k.bit rfl a e.2.2.1) (.bind (.require ?_) .pure))
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun _ _ k =>
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c _ k => Reads.lengthCode.to <| by
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
  rw [Reads, run, e]; exact Parser.feed_ret ..
  rw [show (c.state _).head.aaa = f.operands.mask.getD 0#3 from rfl, e]
  rw [← keep_same.1 (congrArg (·.low) k.same) e]; rfl
  simp only [Form.head, Bool.or_false, Bool.true_and, bne, and_self, *]
  simp only [Form.head, Form.segOverride, e, Option.filter_some] at v ⊢
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp only [List.all_cons, Bool.and_eq_true] at e
  simp only [List.all_cons, Bool.and_eq_true] at e
  simp only [plainSize, Bool.and_eq_true, Bool.not_eq_true', bne] at *
  simpa [e] using this.1.2
  split
  unfold afterLength
  | .b16 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  | .b16 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_b16 _)
  | .b16 | .b32 => ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun _ _ k =>
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => (Reads.long.to (off k.first)).map
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_b32 _)
  | .b64 => .other (Puts.tableOpSize (s := .b64))
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => (Reads.long.to k.first).map
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_wide k.first).1
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.long.bind (.yes k.first .pure)
  | .counted => (rep (r := .rep)).map
  | .masked | .sae => impossible rfl
  | .masked | .sae | .static _ => impossible rfl
  | .masked | .sae | .static _ => impossible rfl
  | .masked | .static _ => .other (a := .sae) (.impossible rfl)
  | .masked | .static _ => impossible rfl
  | .merge w => of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  | .mxcsr => embedded
  | .mxcsr => embedded
  | .mxcsr => embedded.widen rfl
  | .mxcsr => ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun c p k =>
  | .mxcsr | .sae => .other .embedded
  | .none => of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  | .once => (rep (r := .none)).map
  | .sae => rounding [.evexB] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
  | .static r => rounding [.evexB] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
  | .zero w => of id [.aaa, .z] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
  · cases c.d.is64Bit && !c.d.cpu.hasQuirk .amdEncodings
  · cases k : f.operands.rounding.isSome
  · exact .no (congrArg (· && _) (off k.first)) k.stack
  · exact congrArg _ (size_b16 _)
  · exact congrArg _ (size_b32 _)
  · exact congrArg _ (size_wide k.first).1
  · exact consume.bind head.map
  · exact no h (pure.to (by simp_all))
  · exact pure
  · exact pure
  · have : !c.d.is64Bit || c.d.cpu.hasQuirk .amdEncodings := k.first
  · have e : f.operands.noTrack = true := congrArg (·.noTrack) k.same
  · refine head.map.to ?_
  · rw [show (c.state _).head.prefix3E = false from off k.first]; rfl
  · rw [show sizeIn _ (stackOpSize .b16) = _ from size_b16 _, Bool.and_comm]; rfl
  · rw [show sizeIn _ (stackOpSize .b32) = _ from size_b32 _,
  · rw [show sizeIn _ (stackOpSize .b64) = _ from (size_wide k.first).2,
  · simp_all
  · split <;> split <;> simp_all
  ⟨l, .of gs k fun c p car => ⟨a, _, rfl, h c p car, n ▸ afterLength_keeps⟩⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers of prefixes and opcode bits. -/
/-- A reader that may look at ModRM to learn what EVEX.b means. -/
@[expose] public section
def afterLength (f : Form) (ph : Phase) : Phase :=
def sizeIn (m : Mode) (o : Operands) : Size16Up :=
end Puts
end X86.Encode
module
namespace Puts
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Encode.GeneralField
public import X86.Encode.SimdField
public import X86.Encode.SystemField
public import X86.Proofs.Encode.PutsRule
theorem address_read {s} (n : ∀ n ∈ (addressSize s).needs, f.grants c.d n) :
theorem addressSize {s} : Puts [.addr] DecodeM.addressSize s (Encode.addressSize s) := by
theorem afterLength_keeps {ph} (e : ph == .address || false) : afterLength f ph = .address := by
theorem bf16Sae : {r : _} → Puts [.rounding] Decode.bf16Sae r (Encode.bf16Sae r)
theorem branchOpSize {s} : Puts sizeSlots DecodeM.branchOpSize s (Encode.branchOpSize s) := by
theorem broadcasts (c : Ctx f) (e : f.operands.broadcast) :
theorem Carries.bit {b} (k : Carries c T o) (e : o.low = flag b) (a : align T = 2 := by rfl)
theorem Carries.byte (k : Carries c T blank) (a : align T = 2 := by rfl)
theorem Carries.first (k : Carries c T o) (e : o.needs.headD .mmx ∈ o.needs := by exact .head _) :
theorem Carries.opcode (k : Carries c T o) (e : T.contains .low := by rfl) :
theorem Carries.opSize (k : Carries c T o) (s : T.contains .size := by rfl)
theorem Carries.sized (k : Carries c T o) (s : T.contains .size := by rfl)
theorem Carries.stack {s} (k : Carries c sizeSlots (stackOpSize s)) :
theorem Carries.wide (k : Carries c T (opSizeOrByte sz)) (n : sz != .b8) (a : align T = 2 := by rfl)
theorem checkComxLength : Puts [.noLength] Decode.checkComxLength () blank :=
theorem checkMsrImmW : Puts [.w, .long] Decode.checkMsrImmW () blank :=
theorem cond {x} : Puts [.low, .low16] Field.cond x (Encode.cond x) :=
theorem consume {g} : Puts [] (DecodeM.consume g) () blank :=
theorem dataSeg {s} : Puts [.seg] DecodeM.dataSeg s (Encode.dataSeg s) :=
theorem embedded {g} : Puts [.rounding] (Field.embedded g) .mxcsr blank :=
theorem encoding {e} : Puts [] Field.encoding e (Encode.encoding e) :=
theorem er : {r : _} → Puts [.rounding, .static] Field.er r (Encode.er r)
theorem ignoredEr : {r : _} → Puts [.rounding] Field.ignoredEr r (Encode.ignoredEr r)
theorem length {l} : Puts [.length] DecodeM.length l (Encode.length l) :=
theorem lengthCode {l : Length} : Puts [.length] DecodeM.lengthCode l.code (Encode.length l) :=
theorem lock {l} : Puts [.lock] Field.lock l (Encode.lock l) :=
theorem masking : {k : _} → Puts maskSlots Field.masking k (Encode.masking k)
theorem mergeMask {k} : Puts maskSlots Field.mergeMask k (Encode.mergeMask k) :=
theorem modeSize : {s : _} → Puts [] Decode.modeSize s (Encode.modeSize s)
theorem nd_off : Puts [.nd] Field.nd false blank :=
theorem nd_on : Puts [.nd] Field.nd true Encode.nd :=
theorem nf_off : Puts [.mask] Field.nf false blank :=
theorem nf_on : Puts [.mask] Field.nf true Encode.nf :=
theorem noRounding : Puts [] hasEmbeddedRounding false (needing .noRounding) :=
theorem off {b : Bool} (e : (!b) = true) : b = false := Bool.not_eq_true' _ ▸ e
theorem opSize : {s : _} → Puts sizeSlots DecodeM.opSize s (Encode.opSize s)
theorem opSize32or64 : {s : _} → Puts [.w] DecodeM.opSize32or64 s (Encode.opSize32or64 s)
theorem opSizeOrByte :
theorem opSizeOrByte_byte :
theorem opSizeOrByte_wide (k : sz != .b8) :
theorem Reads.addressSize : Reads c DecodeM.addressSize p
theorem Reads.embedded {g} : Reads c (Field.embedded g) p
theorem Reads.hasRounding : Reads c hasEmbeddedRounding p f.operands.rounding.isSome
theorem Reads.lengthCode : Reads c lengthCode p
theorem Reads.maskField {k : Option Writemask} (e : f.operands.mask = k.map
theorem Reads.now {m : DecodeM α} {a} (e : m (c.state p) = .ret (a, c.state p)) :
theorem register_only {x : RmField} (e : x.isRegister) : x.isMemory = false := by
theorem rep {r} : Puts [.rep] Decode.rep r (Encode.rep r) :=
theorem require {b} : Puts [] (DecodeM.require b) () (Encode.require b) := by
theorem rounding {m : DecodeM α} {a} (gs) (l : Only T o) (k : setsOnly o gs)
theorem rounds (c : Ctx f) (e : f.operands.rounding.isSome) :
theorem sae : {r : _} → Puts [.rounding] Field.sae r (Encode.sae r)
theorem seg_read {s} (e : f.operands.seg = some s) : c.h.seg.getD
theorem size_b16 (m : Mode) : sizeIn m (opSize .b16) = .b16 := by cases m <;> rfl
theorem size_b32 (m : Mode) : sizeIn m (opSize .b32) = .b32 := by cases m <;> rfl
theorem size_wide {m : Mode} (e : m.is64Bit) :
theorem stackOpSize {s} : Puts sizeSlots DecodeM.stackOpSize s (Encode.stackOpSize s) := by
theorem tableOpSize : {s : _} → Puts sizeSlots DecodeM.tableOpSize s (Encode.tableOpSize s)
theorem times : {n : _} → Puts [.rep] Decode.times n (Encode.times n)
theorem tracking {t} : Puts [.noTrack] Decode.tracking t (Encode.tracking t) := by
theorem Twin.length {l} : Twin [.length] DecodeM.length (Encode.length l) :=
theorem Twin.opSize {s} : Twin sizeSlots DecodeM.opSize (Encode.opSize s) := by
theorem Twin.sae : {r : _} → Twin [.rounding] Field.sae (Encode.sae r)
theorem Twin.tableOpSize : {s : _} → Twin sizeSlots DecodeM.tableOpSize (Encode.tableOpSize s)
theorem Twin.vexLength {l} : Twin [.length] DecodeM.vexLength (Encode.vexLength l) :=
theorem vexLength {l} : Puts [.length] DecodeM.vexLength l (Encode.vexLength l) :=
theorem zeroUpper : Puts [] Decode.zeroUpper .vzeroupper blank :=
variable {α : Type} {sz : Size} {f : Form} {c : Ctx f} {p : Pos} {T : Slots} {o : Operands}
