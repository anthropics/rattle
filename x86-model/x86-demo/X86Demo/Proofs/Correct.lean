






















        k _ rfl (by erw [first]; rfl)
        stackSize size, 4096].map fun v => (Bits.ofNat 64 v).toBytes := by
        stackTop, pageBytes, ← whole]
      (by simp at room ⊢; omega) (by simpa using k)
      (fun yes => .unary (positive _ (rax ▸ (if_pos yes).symm) rax rsp))
      .ifNegative (fun yes => .pushChar rsp (by simp; omega) ?_) fun no => ?_
      .pop (kept.trans rsp) <| .movImm <| .alu <| again _ _ _ (fun more => ?_) fun done => ?_
      [base + headerSize, 64, 0, base, size, size, 4096, 0, stackTop - stackSize size, 0,
      [codeSegment f, stackSegment f.size] := by
      and_true, codeSegment, stackSegment, stackTop, pageBytes, Bool.and_eq_true, ← whole]
      Bool.and_eq_true, leb_iff, ltb_iff, File.ofList]
      cases op <;> decide +kernel
      Elf.phentsize, base, stackTop]
      Elf.Segment.pageEnd, List.foldl, stackTop, pageBytes, ← whole] at this ⊢
      Ends X rest g ((Nat.toDigits 10 n).map word ++ stack) out) :
      Ends X rest g ((toString n).toList.map word ++ stack) out) :
      exact Nat.sub_eq_zero_of_le (by omega)
      f.uint 120 4], f.get 68, f.get 124) = ([0x0102464C457F, 2, 62, 56, 2, 1, 1], 5#8, 6#8) := by
      fun no => positive _ (rax ▸ (if_neg (ne_true_of_eq_false no)).symm) rax rsp
      g.get .rsp = pointer stack → Ends X _ g stack out from
      ihLeft rfl (by simp; omega) fun g rsp first => .pop rsp <| .binary <|
      List.getElem_replicate] at within value
      List.length_map, List.length_nil] at room ⊢
      out) : Ends X (pushChar c ++ rest) g stack out :=
      rw [if_neg (by omega)]
      simp [Elf.Segment.over, Elf.Segment.parts, codeSegment, ← whole, show size ≠ 0 by omega]
      simp only [Elf.Segment.above, Elf.Segment.pageEnd, codeSegment, stackSegment, leb_iff,
      simp only [Expr.code, List.all_append, *]
      some [⟨1, 4096, codeSegment f⟩, ⟨1, 4096, stackSegment f.size⟩] := by
      stackSize, stackTop, ELF_ET_DYN_BASE, pageBytes,
      words, others, ofBytes_toBytes, codeSegment, stackSegment, ← whole, Bits.bit,
    (by omega)).2 (by omega)
    (due : (bytes ++ text.map fun c => (word c).zext 8) = X.text)
    (Encode.best_some (List.mem_filter.2 ⟨.head _, rfl⟩) (by kernel_rfl))
    (if n.toBitVec.msb then ['-'] else []) ++ Nat.toDigits 10 n.toInt.natAbs := by
    (k : Ends X rest ((g.set .rdx (word c)).set .rsp (pointer (word c :: stack))) (word c :: stack)
    (k : ∀ g, Ends X rest g [] (Wrote X.text)) :
    (k : ∀ g, g.get .rbx = sign → g.get .rsp = pointer ((Nat.toDigits 10 n).map word ++ stack) →
    (k : ∀ g, g.get .rsp = pointer ((toString n).toList.map word ++ stack) →
    (k : ∀ g, g.get .rsp = pointer stack → g.get .rax = e.eval.toBitVec → Ends X rest g stack out) :
    (ProcessImage.plain ⟨writes, exits⟩ output)
    (rax.trans abs_eq) rbx rsp (by omega) fun g rbx rsp =>
    (rbx : g.get .rbx = sign) (rsp : g.get .rsp = pointer stack)
    (room : headerSize + (assemble (program e)).length ≤ X.file.length) :
    (room : stack.length + (assemble e.code).length ≤ X.file.length)
    (room : stack.length + (Nat.toDigits 10 n).length ≤ X.file.length)
    (rsp : g.get .rsp = pointer (text.map word))
    (rsp : g.get .rsp = pointer stack) (room : stack.length + 20 < X.file.length)
    (whole : size = f.size) (small : fits size) : Elf.parse f = some (image f) := by
    .exit (rest := []) fun _ wrote => ⟨wrote.1, wrote.2, rfl⟩
    .mov <| .ifNegative
    .push (word_digit (d := n % 10) (by omega)) rsp ?_ ?_
    .pushNumber rax rfl (by simp; omega) fun g rsp => ?_
    BitVec.toInt_eq_toNat_cond]
    by omega
    codeSegment, stackSegment, ← whole, show 64 < size by omega, pageBytes, base,
    Elf.ProgramHeader.isLoad, Elf.ProgramHeader.isInterpreter, Elf.ProgramHeader.isStack,
    Ends X (Demo.repeatUntilZero .rax pushDigit ++ rest) g stack out := by
    Ends X (e.code ++ rest) g stack out := by
    Ends X (printStack ++ rest) g (text.map word) (Wrote bytes) := by
    Ends X (program e) g [] (Wrote []) := by
    Ends X (pushNumber ++ rest) g stack out := by
    exact (due ▸ k _ :)
    exact ih (n / 10) (by omega) (by omega) rfl rbx rfl
    exact ih rsp (by omega) fun g rsp rax => .unary (k _ rsp (by erw [rax]; rfl))
    exact ihRight rsp (by omega) fun g rsp second => .push second rsp (by omega) <|
    exact k _ rbx rfl
    exact k _ rfl
    exact k _ rsp
    exact ⟨covers_offset within, (code_byte within).trans (by simp [get_ofList, found])⟩
    false, none⟩
    fun g kept fine => .alu <| .ifNegative (fun failed => nomatch fine.symm.trans failed) fun _ =>
    have : (assemble [Demo.push .rax]).length = 1 := by decide +kernel
    have : vdsoRoom + maxShift ≤ taskSize / 6 ∧ vdsoRoom + stackTop ≤ taskSize / 6 * 5 := by decide
    have := mt zero.2 more
    have apart := (Elf.ordered_cons.1 (Elf.ordered_cons.1 ordered).2).1
    have code : (codeSegment f).over [] = [codeSegment f] := by
    have gone : ((codeSegment f).above (stackSegment f.size).pageEnd).memSize = 0 := by
    have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
    have ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
    headerSize, Elf.Segment.pageEnd, stackTop, ELF_ET_DYN_BASE]
    headerSize] at room ⊢
    induction e with
    Int64.toInt_toBitVec]
    is ▸ List.length_append
    kernel_rfl
    kernel_rfl
    omega
    omega
    omega
    omega
    omega
    omega
    Option.filter_eq_some_iff, room, and_true]
    pages.space.footprint_valid (ProcessImage.alone _ ()) ProcessImage.ready l.regs.plain
    PT_INTERP, PT_GNU_STACK, ofBytes_toBytes, words, others, headers, ordered, plain, filled]
    refine ⟨?_, value⟩
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj, ← List.length_eq_zero_iff]
    rw [List.filter_cons_of_neg (a := Elf.Segment.above ..) (by simp [gone])]
    rw [Nat.mod_eq_of_lt (zero.1 done)]
    simp [Elf.programHeaders, Elf.phoff, Elf.ProgramHeader.parse, File.uint, List.range_succ,
    simp [Elf.Segment.isEmpty, stackSegment, ← whole]
    simp [Elf.Segment.parts, codeSegment, stackSegment, ← whole, stack, show size ≠ 0 by omega]
    simp only [Elf.fitsWith, Bool.and_eq_true, leb_iff, beq_iff_eq]
    simp only [Elf.mappings, List.foldl, code]
    simp only [Elf.ordered, Elf.Segment.pageStart, Elf.Segment.pageEnd, Elf.Kind.lowest, leb_iff,
    simp only [Elf.Segment.contains, Elf.Segment.pageStart, Elf.Segment.pageEnd, stackSegment,
    simp only [Elf.Segment.over, List.map, Elf.Segment.below, leb_iff, apart, List.filter_append]
    simp only [Elf.stop, image, reduceCtorEq, if_false, codeSegment, stackSegment,
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    simp only [is, File.bytes, funext (get_ofList _)]
    simp only [is, File.uint, File.bytes, funext (get_ofList _)]
    simp only [List.flatMap_nil, List.append_nil, List.length_replicate,
    simp only [toNat_pointer, stackTop, ELF_ET_DYN_BASE,
    | const n => simp [Expr.code, encodes_movImm]
    | un op | bin op =>
    · rcases use with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl
    ⟨apart, ?_, ⟨.replicate (8 * file.length) 0#8, by simp, fun kind use => ?_⟩, rfl, rfl⟩
  .movImm (.push rfl rsp room k)
  cases l.interpreter.static rfl
  cases l.placed.2 rfl
  cases parsed.symm.trans l.parsed.2
  decide +kernel
  exact (BitVec.ofNat_add ..).symm
  exact .printStack (by simp) rsp (by simp [text, toString, ascii, word, Bits.zext]) fun g =>
  generalize is : header _ ++ assemble (program e) = file at small ⊢
  have apart := wellFormed.spaceApart rfl
  have big : size = 176 + code.length := whole.trans (is ▸ List.length_append)
  have code : e.code.all encodes = true := by
  have empty : pointer [] - pointer (text.map word) = 0#64 ↔ text = [] := by
  have entry : 0 + (base + headerSize) = base + file.length - (assemble (program e)).length :=
  have filled : (stackSegment f.size).isEmpty = false := by
  have headers : Elf.programHeaders f =
  have ok : loadable (.ofList file) launch = true := by rw [loadable, parsed, valid]; rfl
  have ordered : Elf.ordered Elf.Kind.exec.lowest [codeSegment f, stackSegment f.size] = true := by
  have others : ([f.uint 0 6, f.uint 16 2, f.uint 18 2, f.uint 54 2, f.uint 56 2, f.uint 64 4,
  have parsed := parse_image (congrArg File.ofList is.symm) size.symm (size ▸ small)
  have plain : Elf.mappings [codeSegment f, stackSegment f.size] =
  have range := And.intro n.le_toInt n.toInt_lt
  have room : (image f).fitsWith 0 := by
  have room := And.intro m.room X.small
  have short := (Nat.length_toDigits_le_iff (b := 10) (n := n.toInt.natAbs) (k := 20) (by omega)
  have size : file.length = headerSize + (assemble (program e)).length :=
  have stack : stackSize size = (8 * size / 4096 + 1) * 4096 := rfl
  have top : ELF_ET_DYN_BASE = 0x555555554000 := rfl
  have words : [24, 32, 72, 80, 96, 104, 112, 128, 136, 152, 160, 168].map (f.bytes · 8) =
  have zero : Bits.ofNat 64 (n / 10) = 0#64 ↔ n < 10 := by simp [← BitVec.toNat_inj]; omega
  induction e generalizing rest g stack with
  induction n using Nat.strongRecOn generalizing g stack with | ind n ih => ?_
  induction text generalizing g bytes with | nil => contradiction | cons c text ih => ?_
  obtain rfl : File.ofList file = g := l.parsed.1.symm
  omega
  Option.isSome_iff_exists.2
  refine .movImm <| .expr rfl (by simp; omega) fun g rsp rax => .pushChar rsp (by simp; omega) <|
  refine .movImm <| .movImm <| .divTen small rax rfl rfl <| .movImm <| .alu <|
  refine .movImm <| .movImm <| .mov <| .movImm <| .write rfl rfl rsp rfl
  refine .repeatUntilZero (by decide +kernel) fun tail again => ?_
  refine again _ _ _ (fun more => ?_) fun done => ?_
  refine Ends.program rfl (Nat.le_of_eq size.symm) ⟨⟨_, is⟩, encodes_program⟩ _ _
  refine fun g rax rbx rsp => .digits (n := n.toInt.natAbs) (by omega)
  refine fun here _ _ m => repeatUntilZero (by decide +kernel) (fun tail again => ?_) here _ _ m
  refine Halts.total (X := ⟨h.config, .alone, _, file, by omega, _⟩) ?_
  refine ⟨(startExists _ _ _ _ _ 1#64 () good ok (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro e small h launch _ ⟨good, valid, writes, exits, output, rfl⟩
  rintro ⟨s, _, _⟩ ⟨⟨⟨⟨g, _, _⟩, _, pages, _⟩, l, rfl, wellFormed⟩, -, ⟨⟩⟩
  rw [intRegs, l.regs.rip.trans (congrArg _ entry)]
  rw [Nat.toDigits_eq_if (by omega)] at room k
  rw [show toString n = n.toInt.repr from rfl, Int.repr_eq_if, BitVec.msb_eq_toInt,
  rw [word, word, Nat.toNat_digitChar_of_lt_ten digit, Nat.add_comm]
  rw [← List.map_singleton, ← List.map_append] at rsp ⊢
  simp [Elf.isElf, Elf.Kind.parse, Elf.ofHeaders, Elf.phoff, File.uint, image,
  simp [Elf.Segment.valid, Elf.Segment.inFile, Elf.Segment.addrOfOffset, Elf.firstSegmentOk,
  simp [← BitVec.toNat_inj, BitVec.toNat_abs, BitVec.msb_eq_decide, ← Int64.toInt_toBitVec,
  simp only [Demo.program, print, List.append_assoc, assemble_append, List.length_append,
  simp only [Demo.pushNumber, List.append_assoc]
  simp only [Elf.parse, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
  simp only [File.get, File.ofList, ltb_iff]
  simp only [File.uint, List.map_cons, List.cons.injEq, Prod.mk.injEq] at words others
  simp only [fits, base, stackSize, stackTop, ELF_ET_DYN_BASE, pageBytes, File.ofList] at small
  simp only [List.append_assoc]
  simp only [program, List.all_append, code]
  split
  split <;> simp_all
  split <;> split <;> omega
  suffices positive : ∀ g : Table Gpr U64, g.get .rax = n.toBitVec.abs → g.get .rbx = n.toBitVec →
  unfold compile executable elf at small ⊢
  unfold fits base stackTop ELF_ET_DYN_BASE at small
  {out : Traces}
  | bin op left right ihLeft ihRight =>
  | const n => exact .movImm (k _ rsp rfl)
  | un op e ih =>
  · cases empty.1 done
  · erw [toList_toString, if_neg (ne_true_of_eq_false (rbx ▸ no :))] at k
  · erw [toList_toString, if_pos (rbx ▸ yes :)] at k
  · exact ih (mt empty.2 more) rfl ((List.append_assoc ..).trans due)
  · refine l.holds (la := base) apart rfl (.head _) rfl rfl fun k b found => ?_
  · refine l.holds apart rfl (.tail _ (.head _)) rfl ?_ fun k b found => ?_
  · rw [if_neg (mt zero.2 more)] at room k
  · rw [if_pos (zero.1 done)] at k
  · simp [show (-n.toInt).toNat = n.toInt.natAbs by omega, show n.toInt < 0 by omega]
  · simp [show n.toInt.toNat = n.toInt.natAbs by omega, *]
  · split at room <;> simp at room <;> omega
  ⟨.exec, base + headerSize, [codeSegment f, stackSegment f.size], [], [4096, 4096], base + 64, 2,
  ⟨stackTop - stackSize size, stackSize size, 0, 0, true, true, false⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## The code -/
/-! ## The file -/
/-! The compiler is correct. -/
@[expose] public section
def image (f : File) : Elf :=
def stackSegment (size : Nat) : Elf.Segment :=
def word (c : Char) : U64 := .ofNat 64 c.toNat
end X86.Demo
module
namespace X86.Demo
open User Linux WpEnv
public import X86Demo.ProofInfra.Proofs.Start
public import X86Demo.Proofs.Logic
public import X86User.Proofs.Load
theorem abs_eq {n : Int64} : n.toBitVec.abs = .ofNat 64 n.toInt.natAbs := by
theorem compilerCorrect : CompilerCorrect := by
theorem encodes_movImm (n : U64) : encodes (movImm .rax n) = true :=
theorem encodes_program {e : Expr} : (program e).all encodes = true := by
theorem Ends.digits {n sign} (small : n < 2 ^ 64) (rax : g.get .rax = .ofNat 64 n)
theorem Ends.expr {e : Expr} (rsp : g.get .rsp = pointer stack)
theorem Ends.printStack {text : List Char} {bytes} (some : text ≠ [])
theorem Ends.program {e : Expr} (text : X.text = ascii s!"{e.eval}\n")
theorem Ends.pushChar {c} (rsp : g.get .rsp = pointer stack) (room : stack.length < X.file.length)
theorem Ends.pushNumber {n : Int64} (rax : g.get .rax = n.toBitVec)
theorem get_ofList (bytes : List Byte) (i) : (File.ofList bytes).get i = bytes.getD i 0#8 := by
theorem parse_image {size code} {f : File} (is : f = .ofList (header size ++ code))
theorem toList_toString {n : Int64} : (toString n).toList =
theorem word_digit {d} (digit : d < 10) : Bits.ofNat 64 d + word '0' = word d.digitChar := by
variable {X : Setting} {rest : Code} {g : Table Gpr U64} {stack : List U64}
