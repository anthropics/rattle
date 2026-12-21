





























      (exitWith SvmExit.msr (some (Bits.ofNat 64 write)) none)
      exitWith SvmExit.invpcid (some (← anyBits 64)) (some (← anyBits 64))
      g.exitAfter requireCpl0 SvmExit.invlpgb none
      when (← regs).inRealMode (g.exitFirst SvmExit.invlpgbIllegal)
    (g.exitAfter first SvmExit.cr0Selective (moveInfo src))
    else showsIf .heldEventNotIdle pending
    exitWith code (if c.has .decodeAssists || hidden then assist else none) none
    exitWith SvmExit.invpcid (some (← linearStart a)) (some (← readNative kind))
    exitWith SvmExit.ioio (some (Bits.zext 64 (u.port.number ++ low))) (some (← regs).rip)
    first
    g.exitAfter (checksOf (.privileged i)) SvmExit.tlbsync none
    g.exitFirst SvmExit.vmmcall
    g.requireInvlpgb
    g.requireInvlpgb
    i.require
    let c ← cpu
    let hidden ← anyBoolIf (assist.isSome && c.has .hypervisor && !c.has .decodeAssists)
    let how := Bits.ofFlags 4 [(0, u.input), (2, u.string), (3, u.repeated)]
    let low := Bits.zext 16 ((← portAddressing i) ++ Bits.ofNat 3 u.port.bytes ++ how)
    let place := msrPlace [0, 0xC0000000, 0xC0010000] index
    let size ← anyOf .b32 [if (← regs).in64BitMode then .b64 else .b16]
    pure ((← usual ((addressBits size .es).zext 64) everyBit).zext 6)
    pure ()
    requireCpl0
    simple SvmExit.hlt
    simple SvmExit.invlpgb
    ud
    when (!early) u.port.authorize
    when (g.vmcb.intercepts SvmExit.idleHlt) do when (← g.idle) (simple SvmExit.idleHlt)
    when (place.isNone || (← anyMapBit (g.page msrpmBase) (place.toList.map (2 * · + write))))
    whenShown .interceptOrder do
    whenShown .invpcidReportFree do
  allowed
  Bits.ofNat 6 (8 * seg.number + size.bytes / 2)
  checked SvmExit.mwait
  g.exitAfter (checksOf (.privileged i)) (code n.toNat) (some (Bits.ofNat 64 operand.number))
  g.exitAfter first (SvmExit.crWrite cr.number) (moveInfo src)
  gpIf ((← readGpr .b32 .rcx) != 0#32)
  i.runAfter early
  let changed := (← readNative src) ^^^ (← regs).cr0.toBits
  let checked := fun code => g.exitAfter (allFaults (.wait i)) code none
  let closed := anyMapBit (g.page iopmBase) u.numbers
  let counts ← if pending && !acceptsEvents r then anyBool
  let early ← anyBool
  let exempt := index.toNat == AmdMsr.sevStatus && (← cpu).has .sev
  let first := if cr.number == 4 then allFaults i else checksOf i
  let flags := (← regs).systemFlags
  let i := Instr.privileged (.movToCr cr src)
  let index ← readGpr .b32 .rcx
  let n := if ← showsIf .debugAliasResolved (DebugReg.isAlias dr) then dr + 2#3 else dr
  let names := [SvmExit.vmrun, SvmExit.vmload, SvmExit.vmsave].contains op.exitCode
  let pending := g.requested || g.nmiPending || requests != 0#256
  let r := { (← regs) with interruptShadow := .none }
  let requests ← if g.vmcb.flag avicEnable then g.apic.vectors VirtualApic.irr else pure 0#256
  let simple := fun code => g.exitAfter i.require code none
  let u ← portUse i
  let unnamed := fun code => g.exitAfter requireCpl0 code (some 0#64)
  match i with
  match i with
  match i with
  mayGpIf (names && !(← cpu).has .vmcbAddressCheck)
  op.checks
  persist fun r => { r with systemFlags := flags }
  pure (!(counts || g.nmiDue r || g.interruptDue r))
  some ((Bits.ofNat 64 operand.number).setBit 63 true)
  udIf ((← cpu).has .tlbiControl && !g.vmcb.allowsInvlpgb)
  vmExit (.svm ⟨code, info1, info2, some (← regs).rip, []⟩)
  when (!(← regs).monitored.isEmpty) (maybe (checked SvmExit.mwaitArmed))
  when (cr.number == 0 && !Bits.subsetOf changed (bitsAt [1, 3]))
  when (g.vmcb.intercepts code) do
  when (g.vmcb.intercepts SvmExit.msr && !exempt) do
  when (g.vmcb.intercepts SvmExit.mwaitArmed) (setMonitored [])
  when (← par (when early u.port.authorize) closed).2 do
  whenShown .interceptOrder (allFaults (.wait i))
  | .clgi => SvmExit.clgi
  | .clts => unnamed (SvmExit.crWrite 0)
  | .confidential (.snp _) | .confidential (.pvalidate _ _) => pure ()
  | .confidential _ | .move (.enqcmd _ _ _) | .tsx _ | .vmx _ => stuck .system
  | .cpuid => g.exitFirst SvmExit.cpuid
  | .far i => g.interceptFar i
  | .flag (.popf _) => g.exitFirst SvmExit.popf
  | .flag (.pushf _) => g.exitFirst SvmExit.pushf
  | .hlt => do
  | .ins _ size _ => pure (addressBits size .es)
  | .int vector => g.exitAfter (pure ()) SvmExit.swint (some (vector.zext 64))
  | .int1 => g.exitAfter saveFlags SvmExit.icebp none
  | .int3 => g.exitFirst (SvmExit.exception VectorOf.breakpoint)
  | .into => do when (← regs).flags.of (g.exitFirst (SvmExit.exception VectorOf.overflow))
  | .invd => simple SvmExit.invd
  | .invlpg a => do g.exitAfter requireCpl0 SvmExit.invlpg (some (← linearStart a))
  | .invlpga _ => simple SvmExit.invlpga
  | .invlpgb _ => do
  | .invpcid kind a => when (g.vmcb.intercepts SvmExit.invpcid) do
  | .iret _ => g.exitFirst SvmExit.iret
  | .jmpFar _ _ | .callFar _ _ | .retFar _ _ | .bound _ _ _ | .syscall | .sysenter => pure ()
  | .lgdt _ _ => simple SvmExit.gdtrWrite
  | .lidt _ _ => simple SvmExit.idtrWrite
  | .lldt _ => simple SvmExit.ldtrWrite
  | .lmsw _ => Sem.forM unnamed [SvmExit.crWrite 0, SvmExit.cr0Selective]
  | .ltr _ => simple SvmExit.trWrite
  | .monitor _ _ => g.exitAfter (monitorFaults requireMonitor i) SvmExit.monitor none
  | .monitorx _ _ => g.exitAfter (monitorFaults (pure ()) i) SvmExit.monitor none
  | .movFromCr dst cr => g.exitAfter requireCpl0 (SvmExit.crRead cr.number) (moveInfo dst)
  | .movFromDr dst dr => g.interceptDr i SvmExit.drRead dr dst
  | .movToCr cr src => g.interceptCrWrite cr src
  | .movToDr dr src => g.interceptDr i SvmExit.drWrite dr src
  | .mwait | .mwaitx => g.interceptMwait i
  | .outs _ seg size _ => pure (addressBits size seg)
  | .privileged i => g.interceptPrivileged i
  | .rdmsr => g.interceptMsr 0
  | .rdpkru | .wrpkru | .rdpid _ | .random _ _ _ => pure ()
  | .rdpmc => g.exitAfter (allFaults (.system i)) SvmExit.rdpmc none
  | .rdpru => g.exitAfter (allFaults (.system i)) SvmExit.rdpru none
  | .rdtsc => g.exitAfter (checksOf (.system i)) SvmExit.rdtsc none
  | .rdtscp => g.exitAfter (checksOf (.system i)) SvmExit.rdtscp none
  | .rsm => g.exitFirst SvmExit.rsm
  | .sgdt _ _ => g.exitAfter checkUmip SvmExit.gdtrRead none
  | .sidt _ _ => g.exitAfter checkUmip SvmExit.idtrRead none
  | .skinit => SvmExit.skinit
  | .sldt _ => g.exitAfter selectorVisible SvmExit.ldtrRead none
  | .smsw _ => g.exitAfter checkUmip (SvmExit.crRead 0) (some 0#64)
  | .state .xsetbv => g.exitAfter requireXsave SvmExit.xsetbv none
  | .stgi => SvmExit.stgi
  | .str _ => g.exitAfter selectorVisible SvmExit.trRead none
  | .svm .vmmcall => do
  | .svm op => g.exitAfter (blockFaults op) op.exitCode none
  | .sysret _ | .sysexit _ | .erets | .eretu | .swapgs | .clac | .stac | .lkgs _ | .hreset =>
  | .system i => g.interceptSystem i
  | .tlbsync => do
  | .translate _ _ | .load _ | .fence _ | .virt (.isRam _) => true
  | .umonitor _ _ _ | .tpause _ | .umwait _ => stuck .system
  | .urdmsr _ _ | .uwrmsr _ _ | .ptwrite _ _ => stuck .system
  | .vmload _ => SvmExit.vmload
  | .vmmcall => SvmExit.vmmcall
  | .vmrun _ => SvmExit.vmrun
  | .vmsave _ => SvmExit.vmsave
  | .wait i => g.interceptWait i
  | .wbinvd | .wbnoinvd | .repneWbinvd => simple SvmExit.wbinvd
  | .wrmsr => g.interceptMsr 1
  | .wrmsrns | .rdmsrlist | .wrmsrlist | .rdmsrImm _ _ | .wrmsrnsImm _ _ => stuck .system
  | _ => do
  | _ => pure ()
  | q => q.isCheck
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The instructions that an SVM host can intercept, each with the faults that come first.
/-- `assist` is reported only with decode assists, which a hypervisor may hide in part. -/
/-- An old name for DR6 or DR7 usually counts under its own number. -/
/-- Exit if the host intercepts the instruction. -/
/-- MWAIT need not count as armed, since a store may have ended the watch. -/
/-- No virtual event would end a halt, whatever the interrupt shadow. One that is held back counts
/-- SEV_STATUS is exempt. APM 2 15.34.10. -/
/-- The exit usually shows RF clear, as the instruction left it. -/
/-- The segment and address size. IN and OUT use neither, but report a size prefix. -/
/-- The task's map of ports may be read before the host's. -/
/-- What an exit for MOV CR reports. -/
/-- Without the feature, an address that the platform reserves may fault first.
@[expose] public section
APM 2 15.8 to 15.11. -/
APM 3 E.4.9, AMD erratum 1286. -/
as pending under `heldEventNotIdle`, and may under a clear GIF or a trap that is due. -/
def addressBits (size : Size16Up) (seg : Seg) : Bits 6 :=
def allFaults (i : Instr) : Sem Unit := faultsOf Req.onlyReads i.dispatch
def blockFaults (op : SvmOp) : Sem Unit := do
def execPort (i : PortInstr) : Sem Unit := do
def exitAfter (first : Sem Unit) (code : Nat) (assist : Option (Bits 64)) : Sem Unit :=
def exitFirst (code : Nat) : Sem Unit := g.exitAfter (pure ()) code none
def exitWith (code : Nat) (info1 info2 : Option (Bits 64)) : Sem Unit := do
def idle : Sem Bool := do
def Insn.SvmOp.checks (op : SvmOp) : Sem Unit := faultsOf Req.isCheck op.exec
def Insn.SvmOp.exitCode : SvmOp → Nat
def intercept : Instr → Sem Unit
def interceptCrWrite (cr : ControlReg) (src : Gpr) : Sem Unit := do
def interceptDr (i : Privileged) (code : Nat → Nat) (dr : Bits 3) (operand : Gpr) : Sem Unit := do
def interceptFar : FarInstr → Sem Unit
def interceptMsr (write : Nat) : Sem Unit := do
def interceptMwait (i : WaitInstr) : Sem Unit := do
def interceptPrivileged (i : Privileged) : Sem Unit :=
def interceptSystem (i : SystemInstr) : Sem Unit :=
def interceptWait (i : WaitInstr) : Sem Unit :=
def monitorFaults (allowed : Sem Unit) (i : WaitInstr) : Sem Unit := do
def moveInfo (operand : Gpr) : Option (Bits 64) :=
def portAddressing : PortInstr → Sem (Bits 6)
def Req.onlyReads : Req → Bool
def requireInvlpgb : Sem Unit := do
def saveFlags : Sem Unit := unlessShown .int1ExitKeepsRf do
end SvmGuest
end X86
module
namespace SvmGuest
namespace X86
open Insn Sem Virt Vmcb
public import X86.Virt.Intercept
public import X86.Virt.Svm.Insn
variable (g : SvmGuest)
