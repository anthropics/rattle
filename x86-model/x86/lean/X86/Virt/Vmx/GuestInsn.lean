-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.StepTrap
public import X86.Virt.Vmx.GuestOps
public import X86.Virt.Vmx.Refused

/-! Every instruction that a guest runs. Faults for an invalid opcode, for privilege and for the
port map of the task go before most exits. SDM 3C 28.1, 28.3 and 33.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs Insn.SystemAccess

def Instr.jumps (i : Instr) : Bool :=
  match i.control with
  | .near _ | .farTransfer | .int | .syscall | .sysenter | .int1 | .uiret | .xbegin => true
  | _ => false

namespace VmxGuest
variable (g : VmxGuest)

/-- MOV DR exits before any fault. -/
def beforePrivilege : Privileged → Sem Unit
  | .movToDr dr src =>
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 0 src))
  | .movFromDr dst dr =>
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 1 dst))
  | .invpcid _ _ => g.needing .enableInvpcid (pure ())
  | .rdmsrlist | .wrmsrlist => g.needing .enableMsrLists (pure ())
  | _ => pure ()

/-- A trap that is due ends the halt, but an exit shows that it began. -/
def haltOwingTraps : Sem Unit := do
  let r ← regs
  if r.trapDue || r.stepsInstructions then halt else unlessTrapped (pure true) halt

def access : Privileged → SystemAccess
  | .movToCr cr src => { direct with writeCr := g.writeCr (.move cr.number 0 src) }
  | .movFromCr dst cr => { direct with readCr := g.readCr (.move cr.number 1 dst) }
  | .lmsw src => { direct with changeCr0 := fun f v => g.changeCr0 (lmswReport v src) f }
  | .clts => { direct with changeCr0 := fun f _ => g.changeCr0 (pure (.value 0x20#64)) f }
  | .rdmsr => { direct with readMsr := g.readOrExit VmxExit.rdmsr .nothing }
  | .wrmsr => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr .nothing }
  | .wrmsrns => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr (.value 1#64) }
  | .rdmsrImm dst n => { direct with readMsr := g.readOrExit VmxExit.rdmsrImm (namedMsr n dst) }
  | .wrmsrnsImm n src =>
    { direct with writeMsr := g.writeOrExit VmxExit.wrmsrnsImm (namedMsr n src) }
  | .rdmsrlist => { direct with readMsr := g.readListed }
  | .wrmsrlist => { direct with writeMsr := g.writeListed }
  | _ => direct

def runPrivileged (i : Privileged) : Sem Unit :=
  let run := i.execWith (g.access i)
  let unlessOn := fun c => g.runUnless run c (pure ())
  match i with
  | .erets | .eretu => g.keepingNmiBlocked run
  | .hlt => g.runUnless haltOwingTraps .hltExiting (pure ()) VmxExit.hlt (pure .nothing)
  | .rdmsrlist => do
    g.requireBitmaps VmxExit.rdmsrlist
    run
  | .wrmsrlist => do
    g.requireBitmaps VmxExit.wrmsrlist
    run
  | .lgdt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 2 size a)
  | .lidt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 3 size a)
  | .lldt x =>
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 2 (ExitReport.operand x))
  | .ltr x =>
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 3 (ExitReport.operand x))
  | .invlpg a => unlessOn .invlpgExiting VmxExit.invlpg (ExitReport.page a)
  | .invpcid kind a =>
    unlessOn .invlpgExiting VmxExit.invpcid (ExitReport.second kind (ExitReport.memory a))
  | .invd => exitWith VmxExit.invd .nothing
  | .wbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure .nothing)
  | .wbnoinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure (.value 1#64))
  | .repneWbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd do
    return .value (Bits.ofBool 64 (← shows .wbinvdHeedsRepne))
  | .sysret _ | .sysexit _ => do
    run
    g.mayDropNoted
  | .swapgs | .clac | .stac | .movToDr _ _ | .movFromDr _ _ | .lkgs _
  | .invlpga _ | .invlpgb _ | .tlbsync | .hreset | .movToCr _ _ | .movFromCr _ _ | .lmsw _ | .clts
  | .rdmsr | .wrmsr | .wrmsrns | .rdmsrImm _ _ | .wrmsrnsImm _ _ => run

def runSystem (i : SystemInstr) : Sem Unit :=
  let unlessOn := g.runUnless i.run
  let stored := unlessOn .tableExiting
  let counted := fun code =>
    withTsc g.tsc (unlessOn .rdtscExiting requireTsc code (pure .nothing))
  let drawn := fun size dst =>
    pure (ExitReport.nothing.adding
      ((.operandSize, OperandInfo.sizeNumber size) :: OperandInfo.register .reg1 dst))
  match i with
  | .cpuid => exitAfter (checksOf (.system i)) VmxExit.cpuid (pure .nothing)
  | .rdtsc => counted VmxExit.rdtsc
  | .rdtscp => g.needing .enableRdtscp (counted VmxExit.rdtscp)
  | .rdpid _ => g.needing .enableRdtscp i.run
  | .random .rdrand size dst => unlessOn .rdrandExiting (pure ()) VmxExit.rdrand (drawn size dst)
  | .random .rdseed size dst => unlessOn .rdseedExiting (pure ()) VmxExit.rdseed (drawn size dst)
  | .smsw dst => do
    requireSmsw
    dst.write (g.seen .cr0 (← regs).cr0.toBits)
  | .sgdt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 0 size a)
  | .sidt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 1 size a)
  | .sldt x =>
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 0 (ExitReport.wordDest x))
  | .str x =>
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 1 (ExitReport.wordDest x))
  | .rdpmc => unlessOn .rdpmcExiting requirePmc VmxExit.rdpmc (pure .nothing)
  | .urdmsr dst index => g.readUserMsr dst index
  | .uwrmsr index src => g.writeUserMsr index src
  | .rdpkru | .wrpkru | .rdpru | .ptwrite _ _ | .rsm => i.run

def runFar (i : FarInstr) : Sem Unit :=
  match i with
  | .int3 => do
    g.interceptTrap .int3 (pure 0#64)
    g.mayDropNoted
    i.run
  | .int1 => do
    g.recallNoted
    g.interceptTrap .int1 (debugQualification .int1)
    persistGuest { g with breakTrap := false, noted := 0#64 }
    i.run
  | .int vector => do
    readRedirection vector
