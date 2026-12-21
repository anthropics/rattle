-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Elf
public import X86User.Linux.Interface
public import X86User.Machine.AddressSpace

/-! The stack on which Linux starts a program (x86-64 psABI, 3.4). -/

@[expose] public section
namespace X86.User.Linux

/-- The readable bytes of an address space. -/
abbrev ByteView := U64 → Option Byte

def ByteView.Contains (read : ByteView) (a : Nat) (bytes : List Byte) : Prop :=
  a + bytes.length ≤ 2 ^ 64 ∧ ∀ i, i < bytes.length → read (Bits.ofNat 64 (a + i)) = bytes[i]?

/-- `key` occurs once, with this value. -/
def Auxv.Maps (auxv : Auxv) (key : U64) (value : Nat) : Prop :=
  auxv.filter (·.1 == key) = [(key, Bits.ofNat 64 value)]

/-- What a process is told about its program and interpreter. -/
structure Auxv.Describes (auxv : Auxv) (program : Image) (interpreter : Option Image) : Prop where
  phdr : auxv.Maps AT_PHDR (program.base + program.elf.phdr)
  phent : auxv.Maps AT_PHENT Elf.phentsize
  phnum : auxv.Maps AT_PHNUM program.elf.phnum
  pagesz : auxv.Maps AT_PAGESZ pageBytes
  base : auxv.Maps AT_BASE ((interpreter.map (·.base)).getD 0)
  entry : auxv.Maps AT_ENTRY program.entry

/-- The end mark, and the keys for the file, the stack and the vDSO. -/
def loaderAuxKeys : List U64 :=
  [AT_NULL, AT_PHDR, AT_PHENT, AT_PHNUM, AT_PAGESZ, AT_BASE, AT_ENTRY, AT_PLATFORM, AT_RANDOM,
   AT_EXECFN, AT_SYSINFO_EHDR]

namespace Stack

/-- Strings one after the other, each ended by a zero. -/
def cStrings (strings : List (List Byte)) : List Byte := strings.flatMap (· ++ [0#8])

/-- The addresses of strings packed from `a`, then a null pointer. -/
def pointers (a : Nat) : List (List Byte) → List U64
