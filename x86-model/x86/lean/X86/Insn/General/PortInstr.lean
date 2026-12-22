

























      (← p.parts)
    (Sem.forM (StringInstr.mayClearUpper .repPortClearsUpper) (.rcx :: s.pointers))
    (times : Times) : Sem Unit :=
    commitProgress
    element
    element
    let (loc, v) ← par (s.target .write 0) p.read
    let count ← readGpr s.addressSize.size .rcx
    let port : Port := ⟨← Port.numbered number, size⟩
    let port : Port := ⟨← Port.numbered number, size⟩
    let port : Port := ⟨← readGpr .b16 .rdx, size⟩
    let port : Port := ⟨← readGpr .b16 .rdx, size⟩
    p.write (← s.loadSource seg 0)
    permit
    Port.reading (when (!granted) port.authorize) do writeGpr size.size .rax (← port.read)
    port.readString (when (!granted) port.authorize) addressSize times
    port.writeString (when (!granted) port.authorize) seg addressSize times
    Port.writing (when (!granted) port.authorize) do port.write (← readGpr size.size .rax)
    s.advance 1
    s.advance 1
    s.suspend r.flags
    Sem Unit :=
    Sem Unit := do
    Sem.forM (fun x => askPlatform (.portOut x.2 (v.slice (8 * x.1) x.2.width.size.bits)))
    storeAs (← s.atomicity) s.storeKind loc v
    transfer s (pure ())
    transferSome s element left
    whenShown .portSuspendSetsRf setResumeFlag
    writeGpr s.addressSize.size .rcx (count - 1#s.addressSize.bits)
  body
  body
  checkTask
  else [(0, .b16), (2, .b16)]
  else do readParts (← anyBits p.width.size.bits) (← p.parts)
  else if p.number.bit 0 then [(0, .b8), (1, .b16), (3, .b8)]
  else transferRepeated s element
  fence .drain
  fence .drain
  fence .drain
  gpIf (denied.field (p.number.toNat % 8) p.bytes != 0)
  gpIf (← showsIf .highPortMapRefused (0xE000 ≤ᵇ map.toNat))
  if !empty then body else unlessShown .emptyPortRepIdle do
  if extra + 1 == count then fence (.buffered .endString) else do
  if p.aligned then askPlatform (.portIn p)
  if p.aligned then askPlatform (.portOut p v) else do
  if p.bytes == 2 then [(0, .b8), (1, .b8)]
  if s.single then do
  let checkTask := if long then void (longModeTask false) else gpIf (size == .b16)
  let count ← s.remaining
  let denied ← tss.read 16 offset (.generalProtection .zero)
  let empty := s.repeats && (← s.remaining) == 0
  let extra ← anyUpTo (if r.stepsInstructions then 0 else count - 1)
  let long := (← regs).efer.lma
  let made ← anyOf split [split.filter fun x => p.number.toNat + x.1 <ᵇ 2 ^ 16]
  let map ← tss.ioMapBase
  let offset := map.toNat + p.number.toNat / 8
  let r ← regs
  let r ← regs
  let s : StringInstr := ⟨.lods seg times, p.width.size, addressSize⟩
  let s : StringInstr := ⟨.stos times, p.width.size, addressSize⟩
  let size := (← Tss.current).size
  let split ← anyOf [(0, p.width)] [p.alignedParts, (List.range p.bytes).map (·, .b8)]
  let tss := (← regs).tr.table
  lift (Prog.permute (made.map fun x => (x.1, ⟨p.number + Bits.ofNat 16 x.1, x.2⟩)))
  permit
  permit
  permittedFirst permit s (s.source seg 0) <| writing permit <| transfer s do
  permittedFirst permit s (s.target .write 0) <| reading permit <| transfer s do
  pure ((number.map (Bits.zext 16)).getD (← readGpr .b16 .rdx))
  transferSome s element (extra + 1)
  unlessShownIf .systemChecksReorder (!long && size == .b16) checkTask
  when (!r.ioPrivileged || r.inV86Mode) p.checkMap
  when (count != 0) (transferBatch s element count)
  when (s.addressSize == .b32)
  whenShownIf .portOperandFirst (!empty) (void operand)
  | .inPort size number => do
  | .ins size addressSize times => do
  | .outPort size number => do
  | .outs size seg addressSize times => do
  | .succ left => do
  | .zero => pure ()
  | [] => pure v
  | x :: rest => do readParts (v.splice (8 * x.1) (← askPlatform (.portIn x.2))) rest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Ports are a separate space of 65536 byte addresses that devices answer. Code less privileged
/-- A misaligned access may be split, in any order. Parts past the last port wrap around or reach
/-- Input waits for older stores. -/
/-- One element when single-stepping, otherwise from one to all. -/
/-- Output waits for older stores, and the next instruction for the output. SDM 3A 11.2.5, APM 1
/-- Permission is checked first, even with a zero count, except under `portOperandFirst` and
/-- Step the registers as `s` does, with `element` in place of its memory access. -/
/-- The offset and width of the largest aligned parts of a misaligned access. -/
/-- The permission is not looked up again if it was `granted` already. -/
/-- The port may be read even if the store faults. SDM 2 INS. -/
/-- Transfer this many elements, keeping the progress made if one faults. -/
/-- Two bytes of the map are read. A map that starts in the last 8 KB of 64 KB may be refused;
3.8.2. -/
@[expose] public section
`emptyPortRepIdle`. A zero count need not wait for stores. -/
APM 2 12.2.4 and SDM 3B 25.28.5 differ. A 16-bit task may be refused after the reads. -/
def aligned (p : Port) : Bool := p.number.toNat % p.bytes == 0
def alignedParts (p : Port) : List (Nat × Size32Down) :=
def authorize (p : Port) : Sem Unit := do
def bytes (p : Port) : Nat := p.width.size.bytes
def checkMap (p : Port) : Sem Unit := do
def Insn.PortInstr.run (i : PortInstr) : Sem Unit := i.runAfter false
def Insn.PortInstr.runAfter (granted : Bool) : PortInstr → Sem Unit
def numbered (number : Option (Bits 8)) : Sem (Bits 16) := do
def parts (p : Port) : Sem (List (Nat × Port)) := do
def permittedFirst (permit : Sem Unit) (s : StringInstr) (operand : Sem Loc) (body : Sem Unit) :
def read (p : Port) : Sem p.Value := do
def reading (permit body : Sem Unit) : Sem Unit := do
def readParts {n : Nat} (v : Bits n) : List (Nat × Port) → Sem (Bits n)
def readString (p : Port) (permit : Sem Unit) (addressSize : Size16Up) (times : Times) :
def transfer (s : StringInstr) (element : Sem Unit) : Sem Unit :=
def transferBatch (s : StringInstr) (element : Sem Unit) (count : Nat) : Sem Unit := do
def transferRepeated (s : StringInstr) (element : Sem Unit) : Sem Unit := do
def transferSome (s : StringInstr) (element : Sem Unit) : Nat → Sem Unit
def write (p : Port) (v : p.Value) : Sem Unit := do
def writeString (p : Port) (permit : Sem Unit) (seg : Seg) (addressSize : Size16Up)
def writing (permit body : Sem Unit) : Sem Unit := do
end Port
end X86
module
namespace Port
namespace X86
no device. SDM 1 20.3, APM 1 3.8.2.1. -/
open Insn Sem
public import X86.Delivery.Tss
public import X86.Insn.General.StringInstr
public import X86.Sem.Fault
than RFLAGS.IOPL, or in virtual-8086 mode, may use a port only if its bits are clear in a map in
the task-state segment. SDM 1 20.3, 20.5 and 20.6, APM 1 3.8 and 2 12.2.4. -/
