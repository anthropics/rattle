














        (n == 0#4 → (b >>> 4 != 0#8) = false) := by
        (predicateCode v <ᵇ 8 → (b >>> 3 != 0#8) = false ∧ b &&& 7#8 = b) := by
        b.field 2 2 = aggregationBits a / 4 ∧ b.field 4 2 = polarityBits p / 16 := by
        reservedIf]
      (Encode.strControl ⟨c, l, a, p, out⟩) := by
      b.bit 0 = (charBit c == 1) ∧ b.bit 1 = (aggregationBits a == 6) ∧ b.bit 6 = (n != 0) ∧
      b.slice 4 4 = n ∧ Field.modeIn b = m ∧ b.bit 3 = suppresses x ∧ (b >>> 8 != 0#8) = false ∧
      cases x <;> simp_all [run_pure, suppresses]
      FloatPredicate.ofByte b = v ∧ (b >>> 5 != 0#8) = false ∧
      fun g u => by cases g <;> simpa [setBy, blank, Pos.uses] using u,
      fun u => by simpa using u⟩⟩
      run m (c.state p) (xs ++ bs) = some ((a, c.state p), bs)) :
      simp only [Decode.grid, Field.controlByte, run_bind, run_head, Option.bind_some, run_imm8,
    (do return Bits.zext n (← parse (Parser.signed bits))) v (Encode.signed bits v) := by
    (Encode.unsignedPredicate v) := by
    (h : ∀ f (c : Ctx f) p bs, (∀ n ∈ ns, f.grants c.d n) →
    (v.zext 64) (Encode.unsigned v) :=
    all_goals
    cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> exact ⟨rfl, by decide⟩
    cases out <;> cases a <;> (try cases ‹Sign›) <;> cases c <;> cases p <;> decide
    have := back n
    obtain ⟨a, b, c, d, k⟩ := v
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    Option.map_some, Option.bind_some, run_pure, zext_zext (n := 8) (by decide)]
    Puts immSlots (Decode.strControl l x y) ⟨c, l, a, p, out⟩
    Puts immSlots (Field.controlByte d used) v (Encode.imm8 v) :=
    Puts immSlots (Field.unsigned n) v (Encode.unsigned v) :=
    Puts immSlots (parse (Parser.signed bits)) v (Encode.signed bits v) := by
    Puts immSlots Decode.getmantOp (.getmant i s n) (Encode.getmantOp i s n) := by
    Puts immSlots Decode.minmaxOp (.minmax o s r) (Encode.minmaxOp o s r) := by
    Puts immSlots Decode.signedPredicate v (Encode.signedPredicate v) := by
    Puts immSlots m a { blank with imm := xs, needs := ns } := by
    rcases m with _ | _ | _ | _ | _ <;> cases x <;> decide
    rintro _ rfl
    run_long, run_pure, back v ‹_›]
    simp [run_parse, h, Bits.zext]
    simp only [Decode.floatPredicate, Field.controlByte, run_bind, run_head, Option.bind_some]
    simp only [Encode.grid]
    simp only [Field.controlByte, run_bind, run_imm8, Option.bind_some, reservedIf, k]; rfl
    simp only [run_bind, run_parse, h, Option.map_some, Option.bind_some, run_pure]
    split <;> refine const (xs := Bits.toBytes (n := 8) _) rfl fun f c q _ k => ?_
    split <;> simp only [run_bind, run_imm8, Option.bind_some, reservedIf, back.2.1]
    · cases (c.state q).head.encoding == .evex <;> cases x <;> simp_all [run_pure, suppresses]
    · rw [show ((c.state q).head.encoding == .evex) = true from k _ (.head _)]
    ⟨a, { p with imm := rest }, rfl, ?_, rfl,
  (bytes k.1).map.to (zext_zext (by simpa using k.2) v)
  all_goals
  all_goals simp only [Field.is4, Field.vec, Field.reachable, run_bind, run_imm8, Option.bind_some,
  any_goals exact nomatch n .impossible (.head _)
  cases i <;> cases s <;> cases n <;> exact .to (.map (controlByte (by decide))) rfl
  cases o <;> cases s <;> cases r <;> exact .to (.map (controlByte (by decide))) rfl
  cases o <;> cases s <;> exact .to (.map (controlByte (by decide))) rfl
  cases out <;> cases k <;> cases a <;> (try cases ‹Sign›) <;> cases c <;> cases p <;> rfl
  cases p <;> try exact float
  cases v <;> exact .to (.map imm8) rfl
  cases v <;> first | exact impossible rfl | exact .to (.map (controlByte (by decide))) rfl
  cases v <;> first | exact impossible rfl | exact .to (.map (controlByte (by decide))) rfl
  cases x <;> simp_all [suppresses]
  const rfl fun _ _ _ _ _ => by
  const rfl fun _ _ _ _ _ => by rw [run_parse, unsigned_sound (eq_of_beq k)]; rfl
  exact h f c p rest x.needs
  have : ∀ n, n = outputBit out → let b := byte (charBit c + aggregationBits a + polarityBits p + n)
  have back : let b := byte (predicateCode v)
  have back : ∀ n : Bits 4, let b := byte (16 * n.toNat + 8 * flag (suppresses x)) + modeByte m
  have back : ∀ v : VReg, v.toNat <ᵇ 16 → (byte (16 * v.toNat)).field 4 4 = v.toNat := by decide
  have float : Puts immSlots (Decode.grid .half) ⟨n, m, x⟩ (Encode.grid .half ⟨n, m, x⟩) := by
  have k := Bool.and_eq_true_iff.1 k
  imm8.map.to ((by decide : ∀ v : Bits 6, (v.zext 8).zext 6 = v) v)
  obtain ⟨n, m, x⟩ := g
  offset (width sz)
  rcases mode with _ | _ | _ | _ | _ <;> rfl
  refine imm8.map.to ?_
  refine Steps.to (imm8.next (.doneIf fun e => ?_)) rfl
  refine ⟨⟨rfl, rfl, by simpa [marked, blank, lows] using k⟩, fun f c p rest x r e =>
  rw [(by decide : ∀ n : Bits 4, (byte (16 * n.toNat)).slice 4 4 = n)]
  rw [Reads, ready (r rfl), ready (p := { p with imm := rest }) (r rfl), e]
  signed (width .b8)
  signed (width sz)
  simp only [byTwoBits, this _ rfl]
  simp only [Field.imm8, Field.unsigned, run_bind, run_parse, unsigned_sound (n := 8) rfl,
  split
  split
  split <;> refine const (xs := (byte (predicateCode v)).toBytes) rfl fun f c _ _ n => ?_
  split <;> split <;> refine const (xs := (byte (16 * v.toNat)).toBytes) rfl fun _ c _ _ n => ?_
  unfold Encode.floatPredicate
  unfold Encode.is4 Encode.require
  unfold Encode.signed
  unfold Encode.signed
  · exact absurd (eq_of_beq ‹_›) (bne_iff_ne.1 (n _ (.head _)))
  · exact impossible rfl
  · exact impossible rfl
  · refine const rfl fun _ _ _ bs _ => ?_
  · refine const rfl fun _ _ _ bs _ => ?_
  · rw [Nat.mod_eq_of_lt (by simp_all)]; simp
  · rw [show (c.state _).dialect.is64Bit = true from n _ (.head _)]; simp
  · simp [back.2.2 ‹_›, run_pure, back.1]
  · simp [run_pure, back.1]
  · simp [run_pure, back.1]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers of constants. -/
@[expose] public section
end Puts
end X86.Encode
module
namespace Puts
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.PutsPrefix
theorem bytes {n} {v : Bits n} (k : n % 8 == 0) : Puts immSlots (parse (Parser.unsigned n))
theorem const {m : DecodeM α} {a xs ns} (k : ns.any Need.never || ns.all (Need.steady immSlots))
theorem controlByte {d used v} (k : (v >>> used != 0#8) = false) :
theorem floatPredicate {v} : Puts immSlots Decode.floatPredicate v (Encode.floatPredicate v) := by
theorem getmantOp {i s n} :
theorem grid {p g} : Puts immSlots (Decode.grid p) g (Encode.grid p g) := by
theorem imm {v} : Puts immSlots (Field.imm sz) v (Encode.imm sz v) :=
theorem imm6 {v} : Puts immSlots Decode.imm6 v (Encode.imm6 v) :=
theorem imm8 {v} : Puts immSlots Field.imm8 v (Encode.imm8 v) := unsigned rfl
theorem is4 {v} : Puts immSlots Field.is4 v (Encode.is4 v) := by
theorem minmaxOp {o s r} :
theorem modeIn_modeByte (mode) : Field.modeIn (modeByte mode) = mode := by
theorem offset {bits v} (w : Width bits) :
theorem rangeOp {o s} : Puts immSlots Decode.rangeOp (.range o s) (Encode.rangeOp o s) := by
theorem run_imm8 {s bs} (v : Byte) : run Field.imm8 s (v.toBytes ++ bs) = some ((v, s), bs) := by
theorem sha1Stage {v} : Puts immSlots Decode.sha1Stage v (Encode.sha1Stage v) := by
theorem signed {n bits} {v : Bits n} (w : Width bits) : Puts immSlots
theorem signedFor {v} : Puts immSlots (Field.signedFor sz) v (Encode.signedFor sz v) :=
theorem signedImm8 {v} : Puts immSlots (Field.signedImm8 sz) v (Encode.signedImm8 sz v) :=
theorem signedPredicate {v} :
theorem size_bytes (sz : Size) : sz.bits % 8 == 0 && sz.bits ≤ᵇ 64 := by cases sz <;> rfl
theorem strControl {c l a p x y out} (k : out = if outputBit out == 0 then x else y) :
theorem unsigned {n} {v : Bits n} (k : n % 8 == 0 && n ≤ᵇ 64) :
theorem unsignedPredicate {v} : Puts immSlots Decode.unsignedPredicate v
theorem width (sz : Size) : Width (min sz.bits 32) := by cases sz <;> simp [Width, Size.bits]
variable {α : Type} {sz : Size}
