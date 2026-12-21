-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsPrefix

/-! Readers of constants. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size}

theorem run_imm8 {s bs} (v : Byte) : run Field.imm8 s (v.toBytes ++ bs) = some ((v, s), bs) := by
  simp only [Field.imm8, Field.unsigned, run_bind, run_parse, unsigned_sound (n := 8) rfl,
    Option.map_some, Option.bind_some, run_pure, zext_zext (n := 8) (by decide)]

theorem modeIn_modeByte (mode) : Field.modeIn (modeByte mode) = mode := by
  rcases mode with _ | _ | _ | _ | _ <;> rfl

theorem size_bytes (sz : Size) : sz.bits % 8 == 0 && sz.bits ≤ᵇ 64 := by cases sz <;> rfl

namespace Puts

theorem const {m : DecodeM α} {a xs ns} (k : ns.any Need.never || ns.all (Need.steady immSlots))
    (h : ∀ f (c : Ctx f) p bs, (∀ n ∈ ns, f.grants c.d n) →
      run m (c.state p) (xs ++ bs) = some ((a, c.state p), bs)) :
    Puts immSlots m a { blank with imm := xs, needs := ns } := by
  refine ⟨⟨rfl, rfl, by simpa [marked, blank, lows] using k⟩, fun f c p rest x r e =>
    ⟨a, { p with imm := rest }, rfl, ?_, rfl,
      fun g u => by cases g <;> simpa [setBy, blank, Pos.uses] using u,
      fun u => by simpa using u⟩⟩
  rw [Reads, ready (r rfl), ready (p := { p with imm := rest }) (r rfl), e]
  exact h f c p rest x.needs

theorem signed {n bits} {v : Bits n} (w : Width bits) : Puts immSlots
    (do return Bits.zext n (← parse (Parser.signed bits))) v (Encode.signed bits v) := by
  unfold Encode.signed
  split
  · refine const rfl fun _ _ _ bs _ => ?_
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    simp only [run_bind, run_parse, h, Option.map_some, Option.bind_some, run_pure]
  · exact impossible rfl

theorem width (sz : Size) : Width (min sz.bits 32) := by cases sz <;> simp [Width, Size.bits]

theorem bytes {n} {v : Bits n} (k : n % 8 == 0) : Puts immSlots (parse (Parser.unsigned n))
    (v.zext 64) (Encode.unsigned v) :=
  const rfl fun _ _ _ _ _ => by rw [run_parse, unsigned_sound (eq_of_beq k)]; rfl
theorem unsigned {n} {v : Bits n} (k : n % 8 == 0 && n ≤ᵇ 64) :
    Puts immSlots (Field.unsigned n) v (Encode.unsigned v) :=
  have k := Bool.and_eq_true_iff.1 k
  (bytes k.1).map.to (zext_zext (by simpa using k.2) v)
theorem imm8 {v} : Puts immSlots Field.imm8 v (Encode.imm8 v) := unsigned rfl

theorem controlByte {d used v} (k : (v >>> used != 0#8) = false) :
    Puts immSlots (Field.controlByte d used) v (Encode.imm8 v) :=
  const rfl fun _ _ _ _ _ => by
    simp only [Field.controlByte, run_bind, run_imm8, Option.bind_some, reservedIf, k]; rfl

theorem offset {bits v} (w : Width bits) :
    Puts immSlots (parse (Parser.signed bits)) v (Encode.signed bits v) := by
  unfold Encode.signed
  split
  · refine const rfl fun _ _ _ bs _ => ?_
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    simp [run_parse, h, Bits.zext]
  · exact impossible rfl
theorem signedFor {v} : Puts immSlots (Field.signedFor sz) v (Encode.signedFor sz v) :=
  offset (width sz)
theorem imm {v} : Puts immSlots (Field.imm sz) v (Encode.imm sz v) :=
  signed (width sz)
theorem signedImm8 {v} : Puts immSlots (Field.signedImm8 sz) v (Encode.signedImm8 sz v) :=
  signed (width .b8)
theorem is4 {v} : Puts immSlots Field.is4 v (Encode.is4 v) := by
  have back : ∀ v : VReg, v.toNat <ᵇ 16 → (byte (16 * v.toNat)).field 4 4 = v.toNat := by decide
