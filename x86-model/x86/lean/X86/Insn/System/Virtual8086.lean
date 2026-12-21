-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.FarTransfer

/-! Virtual-8086 mode runs real-mode code at level 3. Without I/O privilege, instructions that use
the interrupt flag fault, or with CR4.VME use a virtual flag. SDM 3B 23.2 and 23.3, APM 2 8.10. -/

@[expose] public section
namespace X86
open Sem

/-- A map of 256 bits ends where the port map starts. A clear bit keeps INT n in this mode.
The offset wraps at 4 GB. -/
def Tss.redirects (task : Tss) (vector : Bits 8) : Sem Bool := do
  let ports ← task.table.ioMapBase
  let offset := Bits.ofNat 32 (ports.toNat + vector.toNat / 8) - 32#32
  let byte ← task.table.read 8 offset.toNat (.generalProtection .zero)
  pure (!byte.bit (vector.toNat % 8))

namespace Insn

def checkFlagAccess (size : Size) : Sem Unit := do
  let r ← regs
  gpIf (r.ioplSensitive && !(r.cr4.vme && size == .b16))

def setVirtualFlag (on : Bool) : Sem Unit := do
  gpIf (on && (← regs).systemFlags.vip)
  setSystemFlags fun f => { f with vif := on }

def restoreVirtualFlag (keepsTf : Choice) (popped : SystemFlags) : Sem Unit := do
  when (← regs).ioplSensitive do
    gpIf popped.tf
    setVirtualFlag popped.ie
    whenShownIf keepsTf (← startRegs).systemFlags.tf
      (setSystemFlags fun f => { f with tf := true })

/-- A 16-bit task has no map (SDM 3A 10.6), but chips read one. Only Intel's obey what they read. -/
def Vme.redirects (vector : Bits 8) : Sem Bool := do
  let task ← Tss.current
  if task.size == .b32 then task.redirects vector
  else if ← shows .narrowTaskMapFree then do
    maybe gp
    pure false
  else do quirkIf .narrowTaskRedirects (← task.redirects vector)

def Vme.takes (vector : Bits 8) : Sem Bool := do
  let r ← regs
  if r.inV86Mode && r.cr4.vme then redirects vector else pure false

