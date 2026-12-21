-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Vdso
public import X86User.Linux.State
public import X86User.Machine.UserConfig

/-! A machine that runs Linux, as the process finds it. -/

@[expose] public section
namespace X86.User.Linux

structure Host extends config : UserConfig where
  settings : Settings
  /-- The vDSO, if Linux maps one. -/
  vdsoFile : Option Vdso

def Host.boot (h : Host) : Boot :=
  ⟨h.settings, h.la57, h.vdsoFile, if h.osxsave then h.xcr0.toBits else 0#64, h.fsgsbase⟩

