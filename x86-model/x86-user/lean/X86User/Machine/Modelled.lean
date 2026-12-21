-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Closed

/-! The states about which the model makes a claim. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type}

/-- The record of the last restore is gone, is from user code, or has at most lost components. -/
def RestoreKept (old : Option XrstorInfo) : Option XrstorInfo → Prop
  | none => True
  | some y => y.cpl = ring3 ∨ ∃ all, old = some { y with components := all } ∧
    ∀ k, y.components.bit k → all.bit k

/-- What only the kernel sets is kept, as are the FS and GS bases unless user code may write them.
The data segments are null. -/
structure PrivilegedUnchanged (saved r : Regs) : Prop where
  system : r.system = saved.system
  hidden : NothingPending r.hidden ∧ RestoreKept saved.xrstorInfo r.xrstorInfo
  segments : r.cs = saved.cs ∧ r.ss = saved.ss ∧ nullDataSegments r.user
  flags : r.systemFlags.vm = saved.systemFlags.vm ∧ r.systemFlags.ie = saved.systemFlags.ie ∧
    r.systemFlags.iopl = saved.systemFlags.iopl
  bases : r.cr4.fsgsbase = false → r.fs.base = saved.fs.base ∧ r.gs.base = saved.gs.base

/-- The requests of user code that the model covers. A fetch or write must still have its right.
Supervisor and shadow-stack accesses, enclaves and withdrawing rights to key 0 are left out. -/
def Req.Modelled (space : AddressSpace) (r : Regs) : Req → Prop
  | .translate la acc =>
    (acc.isUser && !acc.isShadow && r.pkru.slice 0 2 == 0#2 && Segmentation.canonical r la)
  | .fetch loc => space.Permits .execute loc
  | .store _ bytes => space.Permits .write bytes.loc
  | .rmw _ loc _ => space.Permits .write loc
  | .persist f => PrivilegedUnchanged r (f r)
  | .changeTlb v => v = .dropFailedWalks
  -- Only ENCLU reads this register in user mode.
  | .platform (.readMsr index) => index.toNat ≠ Insn.IntelMsr.featureControl
  | .platform .random | .platform .clock => True
  | .platform _ | .readApic | .writeApic _ | .translatePhysical _ _ | .virt _ => False
  | .any _ | .choice _ | .load _ | .fence _ => True

/-- INT3, INT 3 or IRET reads its table, under a kernel that intercepts this. -/
def Req.isEmulatedAccess (K : Kernel I κ) (x : κ) : Req → Bool
  | .translate la acc => (readsBreakpointGate la acc || readsUserCodeEntry la acc)
    && K.unpromised x acc.kind la == .emulated
  | _ => false

/-- An instruction stays in user code, or is SYSCALL. -/
def CommitsInModel (saved r : Regs) : (user : Bool) → Prop
  | true => PrivilegedUnchanged saved r
