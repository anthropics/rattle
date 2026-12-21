














    bs ∈ everyWidth write fs := by
    cases e : (leastBytes rest).filter _
    let ⟨_, e⟩ := h d x
    let ⟨f, m, e⟩ := complete_of allLines e
    |>.append encodes.map0F38Lines |>.append encodes.map0F3ALines |>.append encodes.map4Lines
    |>.append encodes.map5Lines |>.append encodes.map6Lines |>.append encodes.map7Lines
    · exact .head _
    · exact .tail _ (least_mem rest _ (Option.filter_eq_some_iff.1 e).1)
    ∃ bs, best write fs = some bs := by
    ⟨f, m, Option.isSome_iff_exists.1 e⟩).portable
  (allForms i).all f m n d bs e
  best_some m e
  cases k : fs.filterMap write
  encodes.oneByteLines.append encodes.x87EscapeLines |>.append encodes.map0FLines
  encodingsDecode d i bs (best_mem e)
  encodingsDecode d i bs (encodings_of_portable x m)
  have m : bs ∈ fs.filterMap write := List.mem_filterMap.2 ⟨f, m, e⟩
  let ⟨_, m, e⟩ := (Somewhere.everywhere (allForms i) fun d x =>
  let ⟨_, m, e⟩ := complete_of allLines e
  let ⟨bs, e⟩ := best_some m e
  let ⟨f, m, e⟩ := List.mem_filterMap.1 m
  let ⟨n, _, m⟩ := List.mem_flatMap.1 m
  obtain ⟨bs, e⟩ := Option.isSome_iff_exists.1 e
  portableEncodingsDecode base d i bs x (best_mem e)
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
  refine List.mem_append_left _ ?_
  unfold best
  | .amx i => decodes.amx i
  | .arithmetic i => decodes.arithmetic i
  | .bitOps i => decodes.bitOps i
  | .branch i => decodes.branch i
  | .cache i => decodes.cache i
  | .cet i => decodes.cet i
  | .confidential i => decodes.confidential i
  | .crypto i => decodes.crypto i
  | .exchange i => decodes.exchange i
  | .far i => decodes.far i
  | .flag i => decodes.flag i
  | .mmxMove i => decodes.mmxMove i
  | .move i => decodes.move i
  | .opmask i => decodes.opmask i
  | .port i => decodes.port i
  | .privileged i => decodes.privileged i
  | .segment i => decodes.segment i
  | .shift i => decodes.shift i
  | .simdCompare i => decodes.simdCompare i
  | .simdConvert i => decodes.simdConvert i
  | .simdFloat i => decodes.simdFloat i
  | .simdInt i => decodes.simdInt i
  | .simdMath i => decodes.simdMath i
  | .simdMove i => decodes.simdMove i
  | .simdShuffle i => decodes.simdShuffle i
  | .stack i => decodes.stack i
  | .state i => decodes.state i
  | .string i => decodes.string i
  | .svm i => decodes.svm i
  | .system i => decodes.system i
  | .tsx i => decodes.tsx i
  | .uintr i => decodes.uintr i
  | .vmx i => decodes.vmx i
  | .wait i => decodes.wait i
  | .x87 i => decodes.x87 i
  | x :: rest, _, rfl => by
  · cases k ▸ m
  · cases leastBytes (List.filterMap write _) <;> exact ⟨_, rfl⟩
  · exact (List.filter_sublist.filterMap _).subset (least_mem _ _ e)
  · exact least_mem _ _ e
  ⟨bs, best_mem e, e⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The round trip. -/
@[expose] public section
end X86
module
namespace X86
open Encode
public import X86.Proofs.Encode.Forms.Arithmetic
public import X86.Proofs.Encode.Forms.General
public import X86.Proofs.Encode.Forms.SimdConvert
public import X86.Proofs.Encode.Forms.SimdFloat
public import X86.Proofs.Encode.Forms.SimdInt
public import X86.Proofs.Encode.Forms.SimdMath
public import X86.Proofs.Encode.Forms.SimdMove
public import X86.Proofs.Encode.Forms.SimdShuffle
public import X86.Proofs.Encode.Forms.System
public import X86.Proofs.Encode.Forms.X87
public import X86.Proofs.Encode.Lines.Map0F
public import X86.Proofs.Encode.Lines.Map0F38
public import X86.Proofs.Encode.Lines.Map0F3A
public import X86.Proofs.Encode.Lines.Map4
public import X86.Proofs.Encode.Lines.Map5
public import X86.Proofs.Encode.Lines.Map6
public import X86.Proofs.Encode.Lines.Map7
public import X86.Proofs.Encode.Lines.OneByte
public import X86.Proofs.Encode.Lines.X87Escape
public import X86.Proofs.Encode.Portable
public import X86.Theory.Theorems
theorem Encode.allForms : (i : Instr) → Good i (forms i)
theorem Encode.allLines : Every (Covers forms) Decode.lines :=
theorem Encode.best_mem {write : Nat → Form → _} {fs bs} (e : best (write 0) fs = some bs) :
theorem Encode.best_some {write fs f} (m : f ∈ fs) (e : (write f).isSome) :
theorem Encode.least_mem : (all : List (List Byte)) → ∀ bs, leastBytes all = some bs → bs ∈ all
theorem encodeComplete : Theorems.EncodeComplete := fun _ _ ⟨_, e⟩ =>
theorem encodeDecodes : Theorems.EncodeDecodes := fun d i bs e =>
theorem encodePortablyComplete : Theorems.EncodePortablyComplete := fun _ i h =>
theorem encodePortablyDecodes : Theorems.EncodePortablyDecodes := fun base d i bs x e =>
theorem encodingsDecode : Theorems.EncodingsDecode := fun d i bs m =>
theorem portableEncodingsDecode : Theorems.PortableEncodingsDecode := fun _ d i bs x m =>
