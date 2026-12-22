














      (fun x => !s.yields x && overlap x.loc (K.effectOf s.kernel a).writes.loc) = false
    && K.unpromised x acc.kind la == .emulated
    (acc.isUser && !acc.isShadow && r.pkru.slice 0 2 == 0#2 && Segmentation.canonical r la)
    (s.threads.get i).pinned.any
    r.systemFlags.iopl = saved.systemFlags.iopl
    ready (s.seenBy K i).kernel = false → W.willReply s.world i q →
    s.threads.get i = .inKernel pins (.ask (.receive q admit ready) k) →
    s.threads.get i = .inKernel pins (.ask (.receive q admit ready) k) →
    s.threads.get i = .running r d (.ask (.platform x.req) k) →
    W.describes s.world i (I.changed q input)
    W.describes s.world i q
    ∀ k, y.components.bit k → all.bit k
    ∃ a w, W.Moves s.world task a w ∧ a.all (s.accepts K)
    ∃ a w, W.Samples s.world i x (x.value r a) w
    ∃ a x w, admit a (s.seenBy K i).kernel = some x ∧ W.Replies s.world i q a w
  -- Only ENCLU reads this register in user mode.
  /-- It also describes whatever a call may find after a race. -/
  /-- The world cannot leave the model. -/
  /-- The world writes pinned bytes only under pins that yield. -/
  acts : ∀ task, s.status = none → W.willMove s.world task →
  bases : r.cr4.fsgsbase = false → r.fs.base = saved.fs.base ∧ r.gs.base = saved.gs.base
  defined : ∀ task a w, s.status = none → W.Moves s.world task (some a) w → I.modelled a
  describes : ∀ i pins q admit ready k,
  describesChange : ∀ i q input, s.disturbed i = some q →
  flags : r.systemFlags.vm = saved.systemFlags.vm ∧ r.systemFlags.ie = saved.systemFlags.ie ∧
  hidden : NothingPending r.hidden ∧ RestoreKept saved.xrstorInfo r.xrstorInfo
  machine : s.machine.Modelled K
  promises : s.KeepsPromises K W
  raceFree : ∀ i j junk, i ≠ j → (s.threads.get i).pinned.any (s.racesWith K j junk) = false
  replies : ∀ i pins q admit ready k,
  samples : ∀ i r d (x : SampleSource) k,
  segments : r.cs = saved.cs ∧ r.ss = saved.ss ∧ nullDataSegments r.user
  system : r.system = saved.system
  threads : ∀ i, (s.threads.get i).Modelled K (s.seenBy K i).kernel i
  worldRaceFree : ∀ i task a w, W.Moves s.world task (some a) w → s.accepts K a →
  | .absent | .ready _ | .running _ _ (.exit (.raise _)) => True
  | .any _ | .choice _ | .load _ | .fence _ => True
  | .changeTlb v => v = .dropFailedWalks
  | .fetch loc => space.Permits .execute loc
  | .inKernel _ (.exit (.fail _)) | .inKernel _ (.exit .unmodelled) => False
  | .inKernel pins (.ask (.choose c) _) => (∃ a, I.allows c a) ∧ pins.intact (K.reach x)
  | .inKernel pins (.ask (.exec g _) _) => (∃ y, K.Loads x i g y) ∧ pins.intact (K.reach x)
  | .inKernel pins rest => (rest.ranges.all (·.accessible (K.reach x)) && pins.intact (K.reach x))
  | .persist f => PrivilegedUnchanged r (f r)
  | .platform (.readMsr index) => index.toNat ≠ Insn.IntelMsr.featureControl
  | .platform .random | .platform .clock => True
  | .platform _ | .readApic | .writeApic _ | .translatePhysical _ _ | .virt _ => False
  | .rmw _ loc _ => space.Permits .write loc
  | .running _ _ (.exit _) => False
  | .running r _ (.ask q _) => Req.Modelled (K.space x) r q ∨ Req.isEmulatedAccess K x q
  | .running saved _ (.ret r) => CommitsInModel saved r r.inUserMode
  | .store _ bytes => space.Permits .write bytes.loc
  | .translate la acc =>
  | .translate la acc => (readsBreakpointGate la acc || readsUserCodeEntry la acc)
  | _ => false
  | false => SyscallEntry saved r
  | none => True
  | some y => y.cpl = ring3 ∨ ∃ all, old = some { y with components := all } ∧
  | true => PrivilegedUnchanged saved r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The states about which the model makes a claim. -/
/-- An instruction stays in user code, or is SYSCALL. -/
/-- Each thread is modelled, and none races with the pinned buffers of another. -/
/-- INT3, INT 3 or IRET reads its table, under a kernel that intercepts this. -/
/-- The next step of the thread is defined, the kernel uses only bytes within its reach, and
/-- The processes are modelled, and the world keeps to its part. -/
/-- The record of the last restore is gone, is from user code, or has at most lost components. -/
/-- The requests of user code that the model covers. A fetch or write must still have its right.
/-- The world can give the replies it calls due, answer instructions, and take the steps it owes. -/
/-- What only the kernel sets is kept, as are the FS and GS bases unless user code may write them.
@[expose] public section
def CommitsInModel (saved r : Regs) : (user : Bool) → Prop
def Req.isEmulatedAccess (K : Kernel I κ) (x : κ) : Req → Bool
def Req.Modelled (space : AddressSpace) (r : Regs) : Req → Prop
def RestoreKept (old : Option XrstorInfo) : Option XrstorInfo → Prop
def Thread.Modelled (K : Kernel I κ) (x : κ) (i : Nat) : Thread I κ → Prop
each pinned buffer still has the physical addresses it was pinned with. -/
end X86.User
module
namespace X86.User
public import X86User.Machine.Closed
structure Closed.KeepsPromises : Prop where
structure Closed.Modelled : Prop where
structure PrivilegedUnchanged (saved r : Regs) : Prop where
structure UserMachine.Modelled (s : UserMachine I κ) : Prop where
Supervisor and shadow-stack accesses, enclaves and withdrawing rights to key 0 are left out. -/
The data segments are null. -/
variable (K : Kernel I κ) (W : World I ω)
variable (s : Closed I κ ω)
variable {I : Interface} {κ ω : Type}
