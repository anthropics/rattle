











    dst.write size.size (if taken then new else old)
    let dst := Address.inReg .es base src.addressSize
    let index := Bits.zext 64 (← readGpr .b8 .rax)
    let line ← readWide .ordinary 512 src
    let loc ← locateMem dst size.bytes .write
    let loc ← locateMem dst size.bytes .write
    let new ← if skip then pure old else src.read
    let old ← readGpr size.size dst.left
    let skip ← if taken then pure false else shows .cmovSkipsLoad
    let taken := cond.holds (← regs).flags
    requireAligned dst 64
    requireLine dst
    storeAs .direct .nonTemporal (← locateMem dst 64 .write) line
    storeAs .direct .nonTemporal loc (← readGpr size.size src)
    storeAs .nonTemporal .nonTemporal loc (← readGpr size.size src)
    void (locateMem dst 64 .write)
    whenShown .movdir64bAlignmentFirst (requireLine dst)
    writeGpr .b8 .rax (← readMem .b8 ⟨seg, .regs (some .rbx) none, index, addressSize⟩)
    writeGpr size.size .rdx (Bits.sshiftRight (← readGpr size.size .rax) size.bits)
    writeGpr size.size dst (Bits.zext size.bits (← effectiveAddress src))
    writeGpr size.size dst (sign.extend size.bits (← src.read))
    writeMem size.size dst (reverseLanes 8 (← readGpr size.size src))
  command
  destination
  let command : Sem Unit := do gpIf (op.reserved (← readWide .bytewise 512 src) != 0)
  let destination : Sem Unit := do
  op.require
  requireAligned a 64
  setOnlyFlag .zf true
  whenShown .enqcmdTargetFirst destination
  whenShownIf .movdir64bOffsetAligned ((← effectiveAddress a).toNat % 64 != 0) (misalignedGp a 64)
  | .bswap .b16 dst => do writeGpr .b16 dst ((← undefinedResult .bswap16 16) [(← gpr dst).toNat])
  | .bswap size dst => do writeGpr size.size dst (reverseLanes 8 (← readGpr size.size dst))
  | .cfcmovcc cond _ move => do if cond.holds (← regs).flags then move.taken else move.skipped
  | .cmovcc cond size dst src => do
  | .cwd size => do  -- CWD CDQ CQO
  | .enqcmd => command.field 0 32
  | .enqcmd => do gpIf (!(← regs).pasidValid)
  | .enqcmd op dst src => op.run (.inReg .es dst src.addressSize) src
  | .enqcmds => command.field 20 11
  | .enqcmds => requireCpl0
  | .extend sign size dst _ src => do
  | .lea size dst src => do
  | .mov _ p => do p.left.write (← p.readRight)
  | .movbeLoad size dst src => do writeGpr size.size dst (reverseLanes 8 (← src.read))
  | .movbeStore size dst src => do
  | .movdir64b base src => do
  | .movdiri size dst src => do
  | .movnti size dst src => do
  | .movrs size dst src => do writeReg dst (← readMem size src)
  | .nop => pure ()
  | .select dst other _ => do writeGprZx dst (← readGpr size other)
  | .toMem _ _ => pure ()
  | .toMem dst src => do writeMem size dst (← readGpr size src)
  | .toReg dst _ => setGpr dst 0#64
  | .toReg dst src | .select dst _ src => do writeGprZx dst (← src.read)
  | .ud2 => ud
  | .xlat seg addressSize => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Data transfer. -/
/-- The linear address must be aligned. SDM 2 MOVDIR64B names the offset, which may fault too. -/
@[expose] public section
def CfcmovOperands.skipped : CfcmovOperands size → Sem Unit
def CfcmovOperands.taken : CfcmovOperands size → Sem Unit
def EnqcmdOp.require : EnqcmdOp → Sem Unit
def EnqcmdOp.reserved (command : Bits 512) : EnqcmdOp → Nat
def EnqcmdOp.run (op : EnqcmdOp) (dst src : Address) : Sem Unit := do
def Move.run : Move → Sem Unit
def requireLine (a : Address) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite
public import X86.Sem.Fault
variable {size : Size}
