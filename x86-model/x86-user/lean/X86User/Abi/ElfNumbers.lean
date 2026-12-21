-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Numbers in ELF files, keys of the auxiliary vector, and other numbers of `execve`. -/

@[expose] public section
namespace X86.User

abbrev ET_EXEC : Nat := 2
abbrev ET_DYN : Nat := 3
abbrev EM_X86_64 : Nat := 62
abbrev PT_LOAD : Nat := 1
abbrev PT_DYNAMIC : Nat := 2
abbrev PT_INTERP : Nat := 3
abbrev PT_GNU_STACK : Nat := 0x6474E551
abbrev DT_NULL : Nat := 0
abbrev DT_HASH : Nat := 4
abbrev DT_STRTAB : Nat := 5
abbrev DT_SYMTAB : Nat := 6
abbrev DT_STRSZ : Nat := 10

abbrev AT_NULL : U64 := 0#64
abbrev AT_EXECFD : U64 := 2#64
abbrev AT_PHDR : U64 := 3#64
abbrev AT_PHENT : U64 := 4#64
abbrev AT_PHNUM : U64 := 5#64
abbrev AT_PAGESZ : U64 := 6#64
abbrev AT_BASE : U64 := 7#64
abbrev AT_FLAGS : U64 := 8#64
abbrev AT_ENTRY : U64 := 9#64
