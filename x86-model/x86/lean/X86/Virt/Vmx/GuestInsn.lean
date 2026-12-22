


















      ((.operandSize, OperandInfo.sizeNumber size) :: OperandInfo.register .reg1 dst))
      (do exitWith VmxExit.vmread (← ExitReport.second field (ExitReport.operand dst)))
      (do exitWith VmxExit.vmwrite (← ExitReport.second field (ExitReport.operand src)))
      (pure (ExitReport.nothing.adding [(.reg1, first.toNat), (.reg2, second.toNat)]))
      fun a v => VmxRoot.readField (g.vmFailValid a v) v size dst field
      fun a v => VmxRoot.writeField (g.vmFailValid a v) (g.setShadowVmcs a) v size field src
      g.interceptTrap .into (pure 0#64)
      g.mayDropNoted
    code (pure (ExitReport.nothing.adding (OperandInfo.register .reg1 control))))
    dst.write (g.seen .cr0 (← regs).cr0.toBits)
    execSenduipi (if g.vmcs.has .tprShadow then g.notifyVirtually else Upid.notify) (← gpr index)
    exitWith VmxExit.xsetbv .nothing
    g.beforePrivilege k
    g.exitIfListed pconfigExiting VmxExit.pconfig
    g.interceptPort p
    g.interceptTrap .int1 (debugQualification .int1)
    g.interceptTrap .int3 (pure 0#64)
    g.interceptXsave s
    g.mayDropNoted
    g.mayDropNoted
    g.mayDropNoted
    g.oneRound p.run
    g.recallNoted
    g.requireBitmaps VmxExit.rdmsrlist
    g.requireBitmaps VmxExit.wrmsrlist
    g.runPrivileged k
    g.runUnless i.run .loadiwkeyExiting requireLoadiwkey VmxExit.loadiwkey
    g.shadowed vmreadBitmap field
    g.shadowed vmwriteBitmap field
    g.throughApic .basic (g.altered i)
    i.dispatch
    i.run
    i.run
    i.run
    i.run
    i.run
    i.run
    k.require
    op.requireDefined
    op.requireDefined
    persistGuest { g with breakTrap := false, noted := 0#64 }
    pure (ExitReport.nothing.adding
    pure .nothing
    readRedirection vector
    requireCpl0
    requireCpl0
    requireSmsw
    requireXsave
    return .value (Bits.ofBool 64 (← shows .wbinvdHeedsRepne))
    run
    run
    run
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 0 (ExitReport.wordDest x))
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 1 (ExitReport.wordDest x))
    udIf (!(← regs).cr4.uintr)
    udIn8086Mode
    udUnlessCpl0
    udUnlessCpl0
    unlessOn .invlpgExiting VmxExit.invpcid (ExitReport.second kind (ExitReport.memory a))
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 2 (ExitReport.operand x))
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 3 (ExitReport.operand x))
    when (g.vmcs.has .enclsExits) (g.exitIfListed enclsExiting VmxExit.encls)
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 0 src))
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 1 dst))
    when (← regs).flags.of do
    withTsc g.tsc (unlessOn .rdtscExiting requireTsc code (pure .nothing))
    { direct with writeMsr := g.writeOrExit VmxExit.wrmsrnsImm (namedMsr n src) }
  if r.trapDue || r.stepsInstructions then halt else unlessTrapped (pure true) halt
  let again := !i.jumps && (← regs).rip == (← startRegs).rip
  let counted := fun code =>
  let drawn := fun size dst =>
  let exit := exitAfter op.requireDefined
  let r ← regs
  let run := i.execWith (g.access i)
  let stored := unlessOn .tableExiting
  let timed := fun code control => g.needing .enableUserWait (unlessOn .rdtscExiting requireTsc
  let unlessOn := fun c => g.runUnless run c (pure ())
  let unlessOn := g.runUnless i.run
  let unlessOn := g.runUnless i.run
  match i with
  match i with
  match i with
  match i with
  match i with
  match i with
  match i with
  match i.control with
  match op with
  notingReads (g.dispatch i)
  whenVmx (·.endTimeout again)
  | .bitOps (.crc32 _ _ _) => g.throughApic .numeric (g.altered i)
  | .cache .pause => g.pause
  | .cache _ | .system _ | .privileged _ | .wait _ | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _
  | .clts => { direct with changeCr0 := fun f _ => g.changeCr0 (pure (.value 0x20#64)) f }
  | .confidential _ => g.throughApic .other (g.altered i)
  | .confidential c => g.runConfidential c
  | .cpuid => exitAfter (checksOf (.system i)) VmxExit.cpuid (pure .nothing)
  | .encls => do
  | .enclu | .snp _ | .pvalidate _ _ | .keyLocker _ => i.run
  | .enclv | .seamops | .seamret => ud
  | .erets | .eretu => g.keepingNmiBlocked run
  | .far f => g.runFar f
  | .fxsave _ _ | .fxrstor _ _ | .xsave _ _ _ | .xrstor _ _ _ | .xgetbv => pure ()
  | .getsec => exitAfter requireSmx VmxExit.getsec (pure .nothing)
  | .hlt => g.runUnless haltOwingTraps .hltExiting (pure ()) VmxExit.hlt (pure .nothing)
  | .int vector => do
  | .int1 => do
  | .int3 => do
  | .into => do
  | .invd => exitWith VmxExit.invd .nothing
  | .invept kind a => exit VmxExit.invept (ExitReport.second kind (ExitReport.memory a))
  | .invlpg a => unlessOn .invlpgExiting VmxExit.invlpg (ExitReport.page a)
  | .invlpga _ | .invlpgb _ | .tlbsync | .hreset | .movToCr _ _ | .movFromCr _ _ | .lmsw _ | .clts
  | .invpcid _ _ => g.needing .enableInvpcid (pure ())
  | .invpcid kind a =>
  | .invvpid kind a => exit VmxExit.invvpid (ExitReport.second kind (ExitReport.memory a))
  | .iret _ => g.keepingNmiBlocked i.run
  | .jmpFar _ _ | .callFar _ _ | .retFar _ _ | .bound _ _ _ => i.run
  | .keyLocker (.loadiwkey first second) =>
  | .ldmxcsr _ | .vldmxcsr _ | .stmxcsr _ | .vstmxcsr _ | .vzeroupper | .vzeroall | .emms
  | .lgdt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 2 size a)
  | .lidt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 3 size a)
  | .lldt x =>
  | .lmsw src => { direct with changeCr0 := fun f v => g.changeCr0 (lmswReport v src) f }
  | .ltr x =>
  | .monitor _ _ => unlessOn .monitorExiting requireMonitor VmxExit.monitor (pure .nothing)
  | .monitorx _ _ | .mwaitx => i.run
  | .move (.enqcmd _ _ _) | .stack _ | .branch _ | .far _ | .port _ | .flag _ | .segment _
  | .move _ | .exchange _ | .arithmetic _ | .shift _ | .bitOps _ =>
  | .movFromCr dst cr => { direct with readCr := g.readCr (.move cr.number 1 dst) }
  | .movFromDr dst dr =>
  | .movToCr cr src => { direct with writeCr := g.writeCr (.move cr.number 0 src) }
  | .movToDr dr src =>
  | .mwait => g.runUnless g.execMwait .mwaitExiting requireMonitor VmxExit.mwait armed
  | .near _ | .farTransfer | .int | .syscall | .sysenter | .int1 | .uiret | .xbegin => true
  | .pbndkb => g.needing .enablePbndkb i.run
  | .pconfig => g.needing .enablePconfig do
  | .port p => do
  | .privileged k => do
  | .random .rdrand size dst => unlessOn .rdrandExiting (pure ()) VmxExit.rdrand (drawn size dst)
  | .random .rdseed size dst => unlessOn .rdseedExiting (pure ()) VmxExit.rdseed (drawn size dst)
  | .rdmsr => { direct with readMsr := g.readOrExit VmxExit.rdmsr .nothing }
  | .rdmsr | .wrmsr | .wrmsrns | .rdmsrImm _ _ | .wrmsrnsImm _ _ => run
  | .rdmsrImm dst n => { direct with readMsr := g.readOrExit VmxExit.rdmsrImm (namedMsr n dst) }
  | .rdmsrlist => do
  | .rdmsrlist => { direct with readMsr := g.readListed }
  | .rdmsrlist | .wrmsrlist => g.needing .enableMsrLists (pure ())
  | .rdpid _ => g.needing .enableRdtscp i.run
  | .rdpkru | .wrpkru | .rdpru | .ptwrite _ _ | .rsm => i.run
  | .rdpmc => unlessOn .rdpmcExiting requirePmc VmxExit.rdpmc (pure .nothing)
  | .rdtsc => counted VmxExit.rdtsc
  | .rdtscp => g.needing .enableRdtscp (counted VmxExit.rdtscp)
  | .repneWbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd do
  | .seamcall => exit VmxExit.seamcall do
  | .sgdt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 0 size a)
  | .sidt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 1 size a)
  | .sldt x =>
  | .smsw dst => do
  | .stack (.enter _ _ _) => g.enterThroughApic (g.altered i)
  | .state s => do
  | .str x =>
  | .string _ | .port (.ins _ _ _) | .port (.outs _ _ _ _) => g.altered i
  | .string s => g.oneRound s.run
  | .swapgs | .clac | .stac | .movToDr _ _ | .movFromDr _ _ | .lkgs _
  | .syscall => g.enterKernel i .syscall
  | .sysenter => g.enterKernel i .sysenter
  | .sysret _ | .sysexit _ => do
  | .system s => g.runSystem s
  | .tdcall => tdcall
  | .tpause control => timed VmxExit.tpause control
  | .uintr (.senduipi index) => do
  | .umonitor _ _ _ => g.needing .enableUserWait i.run
  | .umwait control => timed VmxExit.umwait control
  | .urdmsr dst index => g.readUserMsr dst index
  | .uwrmsr index src => g.writeUserMsr index src
  | .vmcall => exitWith VmxExit.vmcall .nothing
  | .vmclear a => exit VmxExit.vmclear (ExitReport.memory a)
  | .vmfunc => g.execVmfunc
  | .vmlaunch => exit VmxExit.vmlaunch (pure .nothing)
  | .vmptrld a => exit VmxExit.vmptrld (ExitReport.memory a)
  | .vmptrst a => exit VmxExit.vmptrst (ExitReport.memory a)
  | .vmread size dst field => do
  | .vmresume => exit VmxExit.vmresume (pure .nothing)
  | .vmwrite size field src => do
  | .vmx op => g.runVmx op
  | .vmxoff => exit VmxExit.vmxoff (pure .nothing)
  | .vmxon a => exit VmxExit.vmxon (ExitReport.memory a)
  | .wait w => g.runWait w
  | .wbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure .nothing)
  | .wbnoinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure (.value 1#64))
  | .wrmsr => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr .nothing }
  | .wrmsrlist => do
  | .wrmsrlist => { direct with writeMsr := g.writeListed }
  | .wrmsrns => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr (.value 1#64) }
  | .wrmsrnsImm n src =>
  | .xrstor .xrstors _ a => g.supervisorState VmxExit.xrstors a
  | .xsave .xsaves _ a => g.supervisorState VmxExit.xsaves a
  | .xsetbv => do
  | _ => direct
  | _ => false
  | _ => g.throughApic .numeric (g.altered i)
  | _ => i.dispatch
  | _ => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Every instruction that a guest runs. Faults for an invalid opcode, for privilege and for the
/-- A trap that is due ends the halt, but an exit shows that it began. -/
/-- Most of these exit at any privilege level. -/
/-- MOV DR exits before any fault. -/
/-- What `i` does in a guest, apart from the APIC-access page. -/
@[expose] public section
def access : Privileged → SystemAccess
def altered (i : Instr) : Sem Unit :=
def beforePrivilege : Privileged → Sem Unit
def dispatch (i : Instr) : Sem Unit :=
def haltOwingTraps : Sem Unit := do
def Instr.jumps (i : Instr) : Bool :=
def interceptXsave : StateInstr → Sem Unit
def run (i : Instr) : Sem Unit := do
def runConfidential (i : Confidential) : Sem Unit :=
def runFar (i : FarInstr) : Sem Unit :=
def runPrivileged (i : Privileged) : Sem Unit :=
def runSystem (i : SystemInstr) : Sem Unit :=
def runVmx (op : VmxOp) : Sem Unit :=
def runWait (i : WaitInstr) : Sem Unit :=
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs Insn.SystemAccess
port map of the task go before most exits. SDM 3C 28.1, 28.3 and 33.3. -/
public import X86.Insn.StepTrap
public import X86.Virt.Vmx.GuestOps
public import X86.Virt.Vmx.Refused
variable (g : VmxGuest)
