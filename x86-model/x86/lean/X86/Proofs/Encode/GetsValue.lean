
















































      ((byteRegs w.d w.h n lt).elim (k _))))
      (.vsib A.base (Bits.ofNat 5 (A.index.getD 0 + w.h.v4)).toNat A.scale A.disp) n := by
      [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]).map .high).getD (.low (Gpr.ofNumber n))
      Q ⟨w.h.seg.getD (DecodeM.usualSeg (baseOf x)), x, d, w.size⟩ (p.sawRm n)) :
      RmOk w false w.size (.mem (originOf w.h.x4 A) A.disp sib) n := by
      simp; omega
      ⟨rfl, by cases sib; rfl; exact (beq_of_eq (k rfl)).symm⟩⟩
    (b : Gives w sizeSlots (Encode.opSize .b32) 0 → Q .b32 p)
    (bind (mayRejectUnless fun _ => pure (k _))))))))
    (Bits.ofNat 5 (A.index.getD 0 + w.h.v4)).toNat
    (c : w.d.is64Bit → w.h.w → Q .b64 p) : Yields w DecodeM.opSize p Q := by
    (fun e => Yields.narrow (short_of_b16 e)) e false
    (fun e => Yields.narrow (short_of_b16 e)) e sib
    (fun e a => yes ((Gives.ndBit e).needing (c := .holds (.has _)) ⟨rfl, a⟩ rfl)) no)
    (k : Q (w.h.evexB && w.m.field 6 2 == 3) p) : Yields w DecodeM.hasEmbeddedRounding p Q :=
    (k _ (number_ofNumber n lt) (by rw [Encode.gpr, number_ofNumber n lt]; exact e))))))
    (no : Q .mxcsr p) : Yields w (Field.embedded meaning) p Q :=
    (register g).number = n ∧ (register g).fits d h := by
    all_goals cases e : h.rex <;> exact ⟨rfl, by first | exact e | exact congrArg (!·) e⟩
    baseOf (originOf w.h.x4 A) = A.base ∧
    bind (mayRejectUnless fun _ => pure k))))))
    fun _ => pure no
    fun _ _ => (x _ ⟨rfl, Nat.le_refl _, both k eq_of_beq⟩).exact
    fun _ _ => beq_false_of_ne r, fun _ _ => (x _ ⟨rfl, Nat.le_refl _, fun _ => k⟩).exact rfl⟩
    fun A j x => bind (keepAddress (pure (k A j x)))
    fun b => pure (by rwa [b] at k))
    fun e => map (head fun _ => by rwa [lengthOf, e] at k)))
    fun n c => n ((eq_of_beq e).symm.trans c)).needing (c := .holds (.has _)) ⟨rfl, a⟩ rfl)) no)
    fun z => bind (by rwa [addressParser, z] at y)
    Gives w immSlots (Encode.signed bits (v.zext n)) j → Q v (p.sawImm j)) :
    have := k _ _ _ fun _ c => (x.mem c).2
    k A _ ⟨r, u, _, bs, rest, e, rfl⟩⟩
    let g : Reg .b8 := ((if h.rex then none else List.lookup n
    map (long (VvvvOk.read.elim (k _)))))))))
    n = bs.length - rest.length
    RmOk w false w.size
    RmOk w false w.size (.mem x d sib) n) →
    rwa [(x.mem (sib := false) nofun).1] at this))))))
    simp [List.lookup, this, register, number_ofNumber n lt, k, RegField.number, RegField.fits]
    simp_all [Spot.sawModrm, Spot.hasModrm]
    yes ((Bool.and_eq_true_iff.1 e).imp_right eq_of_beq) _)))) fun _ => pure no))
    Yields w (addressParser w.size) ⟨.modrm, n⟩ Q := by
    Yields w (DecodeM.change fun d => { d with address := some A }) ⟨.modrm, n⟩ Q := by
    Yields w (DecodeM.mayRejectUnless d b) p Q := ite (fun e => pure (k e)) fun _ => mayReject
    Yields w (DecodeM.parse (Parser.signed bits)) p Q := by
    Yields w (DecodeM.parse (Parser.unsigned n)) p Q := by
    Yields w (DecodeM.segFor base) p Q := map (head fun _ => k)
    Yields w (do DecodeM.change fun d => { d with address := some A }; return A) q Q)
    Yields w (Field.apxBit g on) p Q :=
    Yields w (Field.belowEight m) p Q :=
    Yields w (Field.register sz m) p Q := by
    Yields w (Field.registerOnly m) p Q :=
    Yields w DecodeM.addressSize p Q := by
    Yields w DecodeM.lengthCode p Q :=
    Yields w DecodeM.mem p Q :=
    Yields w DecodeM.modrmAddress p Q := by
    Yields w DecodeM.state p Q := by
    Yields w Field.maskField p Q :=
    Yields w Field.maskOrTileReg p Q :=
    Yields w Field.nd p Q :=
    Yields w Field.nf p Q :=
    Yields w Field.opcodeNumber p Q := bind (head fun _ => map (head fun _ => k))
    Yields w Field.regNumber p Q :=
    Yields w Field.rmNumber p Q := bind (modrm n (map (head fun _ => k)))
    Yields w Field.vvvvNumber p Q :=
    {o : Option α} → (∀ a, o = some a → Q a p) → Yields w (DecodeM.orInvalid o) p Q
    ∀ g, (register g).number = n → (register g).fits w.d w.h → Q g q) :
    ∀ g, Gpr.number g = n → (Encode.gpr g).fits w.d w.h → Q g q) : Yields w (Field.gpr m) p Q :=
    ∃ rb, o = some rb ∧ rb.rest.length ≤ bs.length - rest.length :=
    ∃ rb, o = some rb ∧ rb.rest.length ≤ bs.length - rest.length ∧ rb.modBits = a ∧ rb.rm = b :=
  .mk w.d { w.h with modrm := some w.m } w.v.tuple none
  all_goals exact map (gpr (x.mono fun _ _ ⟨lt, k⟩ => ⟨lt, fun g => k (.low g)⟩))
  bind (amd (bind (require fun _ => bind mayReject)))
  bind (consume (bind (consume (bind (head fun _ => bind (head fun _ =>
  bind (consume (map (head fun _ => k _ (.maskBits fun e c => e (by simp only [c]; rfl)))))
  bind (hasEmbeddedRounding (fun _ => n) (ite (fun e => bind (consume (map (head fun _ =>
  bind (hasEmbeddedRounding n (ite (fun e => pure (by rwa [lengthOf, e] at k))
  bind (head fun _ => apxBit
  bind (head fun _ => apxBit (fun e a => yes ((Gives.maskBits (x := some 4#3)
  bind (head fun _ => ite (b := w.h.evexB) (fun b => map (peek (n b) (by rwa [b] at k)))
  bind (imm8 fun _ => bind (reservedIf (pure (k _))))
  bind (long (map (head fun _ => k)))
  bind (map (peek n (bind (require fun e => k (eq_of_beq e)))))
  bind (modrmAddress f fun _ _ x => bind (head fun _ => bind (segFor (map (addressSize (by
  bind (peek n (map (head fun _ => k _ (joined _ _ w.parsed.tidy.r))))
  bind (regNumber n fun _ _ => bind (dialect (bind (belowEight (pure
  bind (x.mono fun _ _ k => bind (head fun _ => bind (amd (bind (require fun _ =>
  bind (x.mono fun n _ ⟨lt, k⟩ => bind (dialect (bind (require fun e => pure
  by_cases k : n / 4 = 1
  cases sz
  cases t1; cases t2; cases t3; cases t4 nofun
  exact ite (fun z => bind (by rwa [addressParser, z] at y))
  exact ⟨_, At.take t (length_toBytes _ ▸ l), k _ a⟩
  exact ⟨_, At.take t l, k _ _ (by rw [Encode.signed, a]; exact .bytes (Nat.le_refl _))⟩
  exact ⟨_, t, by rw [t.dialect, t.head]; exact k⟩
  exact ⟨_, t, k _ (t.fresh c)⟩
  exact ⟨_, ⟨rfl, rfl, rfl, fun _ => rfl, .inl rfl, by simp only at t6 ⊢; omega⟩,
  exact ⟨a, rfl, b, c, nofun, (x _ ⟨rfl, Nat.zero_le _, k⟩).short, fun _ _ => beq_false_of_ne r,
  exact ⟨⟨.address, n⟩, ⟨t.1, t.2, t.3, absurd rfl, t.5.imp_right (nomatch ·.2.1), t.6⟩, k⟩
  fun _ bs _ _ _ _ e => by cases bs <;> cases e
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.v4
  have c : p.stage ≠ .address := fun h => by simp [Early, h] at f
  have y := parseAddress (n := p.spent) (by simpa using r) (Q := fun A q =>
  intro n lt
  intro s bs a s' bs' t e
  intro s bs a s' bs' t e
  intro s bs a s' bs' t e
  intro s bs a s' bs' t e
  intro s bs a s' bs' t e
  intro s bs a s' bs' t e
  intro ⟨d, h, t, a, u⟩ bs A s' rest ⟨t1, t2, t3, t4, t5, t6⟩ e
  ite (fun _ _ bs _ _ _ _ e => by cases bs <;> cases e) fun _ => pure k
  ite (fun e => bind (has (bind (require fun a => bind (consume (pure (yes e a)))))))
  let ⟨rb, e, l, _⟩ := x; ⟨rb, e, Nat.le_sub_of_add_le l⟩
  let ⟨rb, e, l, y⟩ := x; ⟨rb, e, Nat.le_sub_of_add_le l, y k⟩
  map (dialect k)
  map (unsigned fun _ _ => k _)
  obtain ⟨-, a, b, c, x⟩ := address_complete rfl r w.scale w.tidy
  obtain ⟨-, a, b, c, x⟩ := vsib_complete rfl r w.scale w.tidy wide k e A.scale
  obtain ⟨_, -, le, -⟩ := x ⟨_, 0, false⟩ ⟨rfl, Nat.zero_le _, nofun⟩
  obtain ⟨a, l⟩ := unsigned_complete c
  obtain ⟨r, u, s, bs, rest, e, rfl⟩ := f
  obtain ⟨r, u, s, bs, rest, e, rfl⟩ := f
  obtain ⟨rfl, -, -, -, x⟩ := address_complete rfl r w.scale w.tidy
  obtain ⟨rfl, u⟩ := t.read n e
  obtain ⟨st, j⟩ := p
  obtain ⟨x, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨xs, a, l⟩ := signed_complete le le' c
  omega
  refine bind (dialect (bind (head fun _ => map (operand64 ?_))))
  refine bind (fresh c fun s e => ?_)
  refine bind (map (modrm f.open (bind (require fun r => bind (consume (bind (addressSize ?_)))))))
  refine ⟨rfl, a, ?_, the (.index b), (x _ ⟨rfl, Nat.zero_le _, fun _ => k⟩).short,
  refine ⟨⟨st, j⟩, ⟨u.1, u.2, u.3, fun c => u.4 ?_, u.5.imp_right ?_, u.6⟩, k⟩ <;> cases st <;>
  rw [e]
  rw [run_addressSize] at e; cases e
  rw [run_change] at e; cases e
  rw [run_parse] at e
  rw [run_parse] at e
  rw [run_state] at e; cases e
  rw [Spot.sawModrm, if_neg c]
  rw [t5.resolve_right fun x => nomatch x.2.1] at t2
  simp only [RmField.indexNumber, Within, bit3, bit4, BitVec.toNat_ofNat] at c ⊢
  split
  split <;> rename_i e
  | none, _ => invalid
  | some _, k => pure (k _ rfl)
  ¬OnRegister w ∧ ∃ u s bs rest, run (addressParser w.size) (w.state u) bs = some ((A, s), rest) ∧
  · exact (Bool.and_eq_true_iff.1 ‹_›).elim c
  · exact a (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))
  · exact b (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))
  · exact bind (x.mono fun n _ ⟨lt, k⟩ => bind (head fun _ => pure
  · have : (n == 4) = false ∧ (n == 5) = false ∧ (n == 6) = false ∧ (n == 7) = false := by
  · obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What the basic readers return. -/
/-- Reading ModRM may leave the spot as it was. -/
/-- The address was read from `n` bytes. -/
@[expose] public section
abbrev Seen.size (w : Seen) : Size16Up := addressSizeOf w.d w.h.prefix67
abbrev Seen.state (w : Seen) : List PrefixField → DecodeState :=
def Found (w : Seen) (A : ModrmAddress) (n : Nat) : Prop :=
end X86.Encode
end Yields
end Yields
module
namespace X86.Encode
namespace Yields
namespace Yields
open Insn Decode
public import X86.Proofs.Encode.GetsParts
theorem addressSize {Q} (k : Q (addressSizeOf w.d w.h.prefix67) p) :
theorem amd {Q} (k : Q (w.d.cpu.hasQuirk .amdEncodings) p) : Yields w DecodeM.amd p Q :=
theorem amdMayIgnore {d f Q} : Yields w (DecodeM.amdMayIgnore d f) p Q :=
theorem apxBit {g on Q} (yes : on = true → w.d.cpu.has .apxNciNddNf → Q true p) (no : Q false p) :
theorem belowEight {m Q} (x : Yields w m p fun n => Q (Bits.ofNat 3 n)) :
theorem byteRegs (d h) : ∀ n < 32,
theorem controlByte {d n Q} (k : ∀ b, Q b (p.sawImm 1)) : Yields w (Field.controlByte d n) p Q :=
theorem embedded {meaning Q} (n : p.stage ≠ .bare) (yes : Rounds w → ∀ x, Q (meaning x) p)
theorem Found.mem {sib} (f : Found w A n) (k : sib = true → w.m.field 0 3 = 4) :
theorem Found.vsib (f : Found w A n) (wide : w.size ≠ .b16) (k : w.m.field 0 3 = 4) :
theorem fresh {Q} (c : p.stage ≠ .address) (k : ∀ s, s.address = none → Q s p) :
theorem gpr {m Q} (x : Yields w m p fun n q => n < 32 ∧
theorem has {f Q} (k : Q (w.d.cpu.has f) p) : Yields w (DecodeM.has f) p Q := map (dialect k)
theorem hasEmbeddedRounding {Q} (n : w.h.evexB → p.stage ≠ .bare)
theorem imm8 {Q} (k : ∀ b, Q b (p.sawImm 1)) : Yields w Field.imm8 p Q :=
theorem keepAddress {Q} (k : Q () ⟨.address, n⟩) :
theorem lengthCode {Q} (n : w.h.evexB → p.stage ≠ .bare) (k : Q (lengthOf w.h w.m) p) :
theorem maskField {Q} (k : ∀ x, Gives w [.mask] (mergeMask x) 0 → Q x p) :
theorem maskOrTileReg {Q} (n : p.stage ≠ .bare) (k : ∀ x, Q x p) :
theorem mayReject {d Q} : Yields w (DecodeM.mayReject d) p Q :=
theorem mayRejectUnless {d b Q} (k : b = true → Q () p) :
theorem mem {Q} (f : Early p) (k : ∀ x d n, (∀ sib, (sib = true → w.m.field 0 3 = 4) →
theorem modrmAddress {Q} (f : Early p) (k : ∀ A n, Found w A n → Q A (p.sawRm n)) :
theorem nd {Q} (yes : Gives w [.nd] Encode.nd 0 → Q true p) (no : Q false p) :
theorem nf {Q} (yes : Gives w [.mask] Encode.nf 0 → Q true p) (no : Q false p) :
theorem opcodeNumber {Q} (k : Q (w.h.opcode.field 0 3 + w.h.b) p) :
theorem operand64 {Q} (k : Q (w.d.is64Bit && w.h.w) p) : Yields w DecodeM.operand64 p Q :=
theorem opSize {Q} (a : Gives w sizeSlots (Encode.opSize .b16) 0 → Q .b16 p)
theorem orInvalid {Q : α → Spot → Prop} :
theorem parseAddress {Q} (r : ¬OnRegister w) (k : ∀ A j, Found w A j → Q A ⟨.modrm, n + j⟩) :
theorem peek {Q} (n : p.stage ≠ .bare) (k : Q w.m p) : Yields w DecodeM.modrm p Q := by
theorem register {m} {Q : Reg sz → Spot → Prop} (x : Yields w m p fun n q => n < 32 ∧
theorem registerOnly {m Q} (n : p.stage ≠ .bare) (k : OnRegister w → Yields w m p Q) :
theorem regNumber {Q} (n : p.stage ≠ .bare) (k : ∀ x, Within x w.h.r → Q x p) :
theorem reservedIf {d b Q} (k : Q () p) : Yields w (DecodeM.reservedIf d b) p Q :=
theorem rmNumber {Q} (n : p.stage ≠ .bare) (k : Q (w.m.field 0 3 + w.h.b) p.sawModrm) :
theorem Seen.tidy {u} : Tidy (w.state u).head := { w.parsed.tidy with }
theorem segFor {base Q} (k : Q (w.h.seg.getD (DecodeM.usualSeg base)) p) :
theorem signed {n bits Q} (le : bits ≤ n) (le' : n ≤ 64) (k : ∀ (v : Bits 64) j,
theorem unsigned {n Q} (k : ∀ v : Bits 64, (v.zext n).zext 64 = v → Q v (p.sawImm (n / 8))) :
theorem vvvvNumber {Q} (k : ∀ n, n < 32 → VvvvOk w (.vec n) → Q n p) :
theorem Written.exact {o bs rest e a b} (x : Written o bs rest e a b) (k : e) :
theorem Written.short {o bs rest e a b} (x : Written o bs rest e a b) :
variable {A : ModrmAddress} {n : Nat}
variable {α : Type} {sz : Size} {w : Seen} {p : Spot}
