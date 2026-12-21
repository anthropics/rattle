-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Board
import X86Run.Fast.Block

/-! The machine at reset, with firmware, a kernel and its parameters in memory. -/
namespace X86.Boot

/-- At FFFFFF80H. It enters 64-bit mode and follows the 64-bit boot protocol of Linux. -/
def firmware : List Byte :=
  [0x66, 0xB9, 0x1B, 0, 0, 0,                 -- mov ecx, APIC_BASE
   0x0F, 0x32,                                -- rdmsr
   0x80, 0xCC, 4,                             -- or ah, 4: x2APIC mode
   0x0F, 0x30,                                -- wrmsr
   0x66, 0xB9, 0x80, 0, 0, 0xC0,              -- mov ecx, EFER
   0x0F, 0x32,                                -- rdmsr
   0x80, 0xCC, 1,                             -- or ah, 1: long mode
   0x0F, 0x30,                                -- wrmsr
   0x66, 0xB8, 0x20, 0, 0, 0,                 -- mov eax, PAE
   0x0F, 0x22, 0xE0,                          -- mov cr4, eax
   0x66, 0xB8, 0, 0x90, 0, 0,                 -- mov eax, 9000H
   0x0F, 0x22, 0xD8,                          -- mov cr3, eax
   0x0F, 0x01, 0x16, 0, 5,                    -- lgdt [500H]
   0x66, 0xB8, 0x11, 0, 0, 0x80,              -- mov eax, PG | ET | PE
   0x0F, 0x22, 0xC0,                          -- mov cr0, eax
   0x66, 0xEA, 0xC2, 0xFF, 0xFF, 0xFF, 16, 0, -- jmp 10H:FFFFFFC2H, the next line
   0xB8, 0x18, 0, 0, 0,                       -- mov eax, 18H
   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0,        -- mov ds, eax; mov es, eax; mov ss, eax
   0xBE, 0, 0x70, 0, 0,                       -- mov esi, 7000H
   0xFF, 0x24, 0x25, 8, 5, 0, 0].rightpad     -- jmp [508H]
  0x70 0 ++ [0xEB, 0x8E]                      -- reset: jmp FF80H

def rom : Contents := .ofFn fun a => if a < 0xFFFFFF80 then 0 else firmware.getD (a - 0xFFFFFF80) 0

/-- Numbers with their sizes, lowest byte first. -/
def bytes (numbers : List (Nat × Nat)) : ByteArray :=
  List.toByteArray <| numbers.flatMap fun (size, v) =>
    (List.range size).map fun k => (v >>> (8 * k)).toUInt8

def number (file : ByteArray) (a size : Nat) : Nat :=
  (file.extract a (a + size)).toList.foldr (fun x v => x.toNat + 256 * v) 0

/-- Bytes at an address. -/
abbrev Piece := Nat × ByteArray

structure Kernel where
  entry : Nat
  /-- The end of the memory it needs to start. -/
  past : Nat
  pieces : List Piece
  /-- The setup header of the boot protocol. -/
  header : ByteArray

/-- A 64-bit vmlinux (ELF) or bzImage file. -/
def Kernel.parse (file : ByteArray) : Option Kernel :=
  let word (a) := number file a 8
  if number file 0 5 == 0x2464C457F then
    let headers := (List.range (number file 56 2)).map (word 32 + number file 54 2 * ·)
    if headers.any (file.size < · + 56) then none else
    let loaded := headers.filter (number file · 4 == 1)
    let stop (h) := word (h + 8) + word (h + 32)
    if loaded.any (file.size < stop ·) then none else
    some ⟨word 24, (loaded.map fun h => word (h + 24) + word (h + 40)).foldl max 0,
      loaded.map fun h => (word (h + 24), file.extract (word (h + 8)) (stop h)),
      bytes [(13, 0), (4, 0xAA55)] ++ "HdrS".toUTF8 ++ bytes [(2, 0x20F)]⟩
  else if file.extract 0x202 0x206 == "HdrS".toUTF8 && (word 0x236).testBit 0 then
    let (target, code) := (word 0x258, file.extract (512 * (number file 0x1F1 1 + 1)) file.size)
    if code.size + 16 ≤ 16 * number file 0x1F4 4 then none else
    some ⟨target + 0x200, target + number file 0x260 4, [(target, code)],
      file.extract 0x1F1 (0x202 + number file 0x201 1)⟩
  else none
