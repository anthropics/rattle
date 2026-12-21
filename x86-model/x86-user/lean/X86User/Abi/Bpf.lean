-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Numbers in `seccomp` filters: opcodes of classic BPF, the architecture, and actions. -/

@[expose] public section
namespace X86.User.Linux

/-! Classes, in bits 0 to 2. Class 7 copies between the registers. -/

abbrev BPF_LD : Nat := 0
abbrev BPF_LDX : Nat := 1
abbrev BPF_ST : Nat := 2
abbrev BPF_STX : Nat := 3
abbrev BPF_ALU : Nat := 4
abbrev BPF_JMP : Nat := 5
abbrev BPF_RET : Nat := 6

/-! Bits 4 to 7 of a load. -/

abbrev BPF_IMM : Nat := 0x00
abbrev BPF_ABS : Nat := 0x20
abbrev BPF_MEM : Nat := 0x60
abbrev BPF_LEN : Nat := 0x80

/-! Of arithmetic. -/

abbrev BPF_ADD : Nat := 0x00
abbrev BPF_SUB : Nat := 0x10
abbrev BPF_MUL : Nat := 0x20
