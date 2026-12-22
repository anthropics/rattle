
















































           mxcsr := Mxcsr.initial, tiles := Tiles.initial, pkru := 0#32
           pasid := 0#64, cet := Cet.initial, uintr := Uintr.initial }
           vec := Table.const 0#512, mask := Table.const 0#64, x87 := X87.initial
      ++ XsaveField.vectors 160 0 a.mode.lowVectors 0 128
      control := X87Control.ofBits (x.lane 16 0), status := X87Status.ofBits (x.lane 16 1) }
      let cut := (x.zext width).sext 64
      let dropped ← showsIf .restoreClearsSelectors (a.mode.is64Bit && x.slice 32 16 != 0#16)
      let s := if dropped then 0#16 else x.slice 32 16
      let whole ← showsIf .restoreKeepsPointers (cut != x.zext 64)
      let width ← kept
      pure fun r => { r with x87 := set ((x.slice 0 32).zext 64) s r.x87 }⟩
      pure fun r => { r with x87 := set (if whole then x.zext 64 else cut) 0#16 r.x87 }⟩
      { r with vec := r.vec.set v ((r.vec.get v).splice lo x) }
     .uintrFlag, .ofUintr 24 .upid, .ofUintr 32 .uirr, .ofUintr 40 .uitt]
     cetS, hdc, uintr, lbr, hwp, tilecfg, tiledata, apx]
     { f with lastData := p, lastDs := s }]
     { f with lastIp := p, lastCs := s },
    (address : X87 → Bits 64) (selector : X87 → Bits 16)
    (if a.format.isCompacted then [.mxcsr a.cpu] else [])
    (set : Bits 64 → Bits 16 → X87 → X87) : XsaveField :=
    (set : Bits 64 → RegUpdate) : XsaveField :=
    [.ofMsr 0 (MiscMsr.admit · · .pasid) (·.pasid) fun x r => { r with pasid := x }]
    [.ofUintr 0 .handler, .ofUintr 8 .stackAdjust, { XsaveField.ofUintr 16 .misc with bytes := 5 },
    [x87, sse, avx, bndregs, bndcsr, opmask, zmmHi256, hi16Zmm, pt, pkru, pasid, cetU,
    admit (← cpu) (x.zext 64)
    c.get r == c.get s
    fun x => parseMxcsr (x.zext 32)⟩
    gpIf (x.slice 0 23 != 0#23)
    let shown := fun f => a.cpu.savedSelector (selector f)
    let v := Bits.ofNat 5 (first + i)
    plain (start + i * (len / 8)) (len / 8) (fun r => (r.vec.get v).slice lo len) fun x r =>
    pure (set (x.zext 64))⟩
    pure fun r => r⟩
    pure fun r => { r with uintr.uif := x.bit 23 }⟩
    stuckUnless (modelled x)
    used := used }
    { f with reg := f.reg.set (f.physical ⟨Bits.ofNat 3 i⟩) x }
    { f.withShortTags (x.lane 8 4) with
    { r with cet := reg.assign r.cet x }
    { r with gpr := r.gpr.set (extendedGpr i) x }
    { r with mask := r.mask.set ⟨Bits.ofNat 3 i⟩ x }
    { r with tiles := r.tiles.withConfig (if Tiles.configures x then x else 0#512) }
    { r with tiles := r.tiles.withRows t ((tile r).row.set (Bits.ofNat 4 i) x) }
    { r with uintr := reg.assign r.uintr x }
    ⟨offset, 8, 6, fun r => Bits.zext 512 (shown r.x87 ++ (address r.x87).zext 32), fun x => do
    ⟨offset, 8, 8, fun r => (address r.x87).zext 512, fun x => do
   pointer a 16 dataPointerBits (·.lastData) (·.lastDs) fun p s f =>
   pointer a 8 addressBits (·.lastIp) (·.lastCs) fun p s f =>
  (k.contents a).map fun c => { c with offset := k.start a + c.offset }
  (k.contents { a with pointers := .b32 } ++ k.contents { a with pointers := .b64 }).all fun c =>
  (List.range count).map fun i =>
  (offset bytes : Nat)
  /-- Bytes above this many are reserved. -/
  /-- The effect of restoring a value, which may be refused. -/
  [ofX87 6 2 2 (·.lastOpcode) fun x f => { f with lastOpcode := x },
  Bits.ofFlags 64 (ks.map fun k => (k.number, true))
  cpu : CpuModel
  deriving DecidableEq
  format : XsaveFormat
  get : Regs → Bits 512
  gpIf (x &&& ~~~(← cpu).mxcsrMask != 0#32)
  if !a.format.isCompacted && requested.any [.sse, .avx].contains then [.mxcsr a.cpu] else []
  if c.has .misalignedSse then 0x2FFFF#32 else 0xFFFF#32
  if c.has .x87NoSelectors then 0#16 else s
  let t : TReg := ⟨Bits.ofNat 3 (i / 16)⟩
  let tile := fun (r : Regs) => r.tiles.tile.get t
  List.filter (·.isIn set)
  match a.pointers with
  mode : Mode
  ofMsr offset (fun c x => reg.admit c x) (reg.read ·.cet) fun x r =>
  ofMsr offset (fun c x => reg.admit c x) (reg.read ·.uintr) fun x r =>
  ofX87 (32 + 16 * i) 16 10 (·.st ⟨Bits.ofNat 3 i⟩) fun x f =>
  ofX87 0 6 5 (fun f => f.shortTags ++ f.statusWord ++ f.control.toBits) fun x f =>
  parse : Bits 512 → Sem RegUpdate
  plain (64 * i) 64 (fun r => (tile r).row.get (Bits.ofNat 4 i)) fun x r =>
  plain (8 * i) 8 (fun r => r.gpr.get (extendedGpr i)) fun x r =>
  plain (8 * i) 8 (fun r => r.mask.get ⟨Bits.ofNat 3 i⟩) fun x r =>
  plain 0 64 (fun r => r.tiles.config) fun x r =>
  pointers : Size32Up
  pure (if (← cpu).has .la57 || (← shows .pointersWide) then 57 else 48)
  pure fun r => { r with mxcsr := .ofBits x }
  used : Nat
  { plain offset bytes (fun r => get r.x87) fun x r => { r with x87 := set x r.x87 } with
  { r with gpr := (List.range 16).foldl (fun t i => t.set (extendedGpr i) 0#64) r.gpr
  | .b32 =>
  | .b64 =>
  | apx => (List.range 16).map .extended
  | apx => 19
  | avx => 2
  | avx => XsaveField.vectors 0 0 a.mode.lowVectors 128 128
  | bndcsr => 4
  | bndcsr => [.absent 16 (· == 0#512)]
  | bndregs => 3
  | bndregs => [.absent 64 (· == 0#512)]
  | cetS => (List.range 3).map fun i => .ofCet (8 * i) (.plSsp (Bits.ofNat 2 i))
  | cetS => 12
  | cetU => 11
  | cetU => [.ofCet 0 .uCet, .ofCet 8 (.plSsp ring3)]
  | cetU | cetS | hdc | uintr | lbr | hwp | tilecfg | tiledata | apx
  | hdc => 13
  | hdc | lbr | hwp => [.absent 8 fun _ => true]
  | hi16Zmm => 7
  | hi16Zmm => if a.mode.is64Bit then XsaveField.vectors 0 16 16 0 512 else []
  | hwp => 16
  | lbr => 15
  | opmask => (List.range 8).map .mask
  | opmask => 5
  | pasid =>
  | pasid => 10
  | pkru => 9
  | pkru => [.plain 0 4 (·.pkru) fun x r => { r with pkru := x }]
  | pt => 8
  | pt => [.absent 8 (!·.bit 0)]
  | sse =>
  | sse => 1
  | tilecfg => 17
  | tilecfg => [.tileShapes]
  | tiledata => (List.range 128).map .tileRow
  | tiledata => 18
  | uintr =>
  | uintr => 14
  | x87 => .x87Words :: XsaveField.x87Last a ++ (List.range 8).map .stack
  | x87 => 0
  | x87 | sse | avx | bndregs | bndcsr | opmask | zmmHi256 | hi16Zmm | pt | pkru | pasid
  | zmmHi256 => 6
  | zmmHi256 => XsaveField.vectors 0 0 a.mode.lowVectors 256 256
  ⟨0, bytes, bytes, fun _ => 0#512, fun x => do
  ⟨21, 3, 3, fun r => Bits.ofFlags 512 [(23, r.uintr.uif)], fun x => do
  ⟨mxcsrStart, 8, 8, fun r => Bits.zext 512 (c.mxcsrMask ++ r.mxcsr.toBits),
  ⟨offset, 8, 8, fun r => (get r).zext 512, fun x => do
  ⟨offset, bytes, bytes, fun r => (get r).zext 512, fun x => pure (set (x.zext n))⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The contents of a save area: each component is a list of fields, about one per register. Unused
/-- An offset with its selector, or a 64-bit offset alone, of which a restore sign-extends the low
/-- An unsupported configuration restores as the initial one. SDM 1 13.5.14. -/
/-- An x87 selector as it is saved. -/
/-- Every component in its initial state. SDM 1 13.6. -/
/-- How one instruction sees a save area. -/
/-- Offsets are from the start of the component. The x87 stack is restored after the word that
/-- R16 to R31. -/
/-- Refuses what a write to the MSR refuses. -/
/-- Registers the model does not hold. Restoring a value that is not `modelled` is stuck. -/
/-- The `len` bits from bit `lo` of `count` registers, starting with register `first`. -/
/-- The bits of MXCSR that may be set. -/
/-- The model keeps the component's state. It keeps none for monitoring and power controls. -/
/-- The standard layout moves MXCSR whenever SSE or AVX state is requested. -/
/-- The top bit of the word it shares with a 5-byte register. -/
/-- The width of an address (SDM 3A 4.5.3), which may be 57 bits even if that is not reported. -/
@[expose] public section
`kept` bits. On AMD it may clear the selector or keep all 64 bits. SDM 1 8.1.8, 3A 4.5.3. -/
abbrev RegUpdate := Regs → Regs
bytes inside a field are stored as zero. SDM 1 13.5, APM 2 11.5.10. -/
def absent (bytes : Nat) (modelled : Bits 512 → Bool) : XsaveField :=
def addressBits : Sem Nat := do
def agrees (a : XsaveView) (r s : Regs) (k : XsaveComponent) : Bool :=
def among (set : Bits 64) : List XsaveComponent :=
def contents (a : XsaveView) : XsaveComponent → List XsaveField
def CpuModel.mxcsrMask (c : CpuModel) : Bits 32 :=
def CpuModel.savedSelector (c : CpuModel) (s : Bits 16) : Bits 16 :=
def dataPointerBits : Sem Nat := do if ← quirk .dataPointerKeptWhole then pure 64 else addressBits
def extended (i : Nat) : XsaveField :=
def extendedGpr (i : Nat) : Gpr := Gpr.ofNumber (16 + i)
def fields (a : XsaveView) (k : XsaveComponent) : List XsaveField :=
def isIn (k : XsaveComponent) (set : Bits 64) : Bool := set.bit k.number
def mask (i : Nat) : XsaveField :=
def mxcsr (c : CpuModel) : XsaveField :=
def number : XsaveComponent → Nat
def ofCet (offset : Nat) (reg : CetMsr) : XsaveField :=
def ofMsr (offset : Nat) (admit : CpuModel → Bits 64 → Sem Unit) (get : Regs → Bits 64)
def ofUintr (offset : Nat) (reg : UintrMsr) : XsaveField :=
def ofX87 (offset bytes used : Nat) (get : X87 → Bits n) (set : Bits n → X87 → X87) : XsaveField :=
def parseMxcsr (x : Bits 32) : Sem RegUpdate := do
def plain (offset bytes : Nat) (get : Regs → Bits n) (set : Bits n → RegUpdate) : XsaveField :=
def pointer (a : XsaveView) (offset : Nat) (kept : Sem Nat)
def Regs.xsaveInitial (r : Regs) : Regs :=
def stack (i : Nat) : XsaveField :=
def start (a : XsaveView) (k : XsaveComponent) : Nat := a.format.offset a.cpu k.number
def tileRow (i : Nat) : XsaveField :=
def tileShapes : XsaveField :=
def toBits (ks : List XsaveComponent) : Bits 64 :=
def tracked (k : XsaveComponent) : Bool := ![pt, hdc, lbr, hwp].contains k
def uintrFlag : XsaveField :=
def vectors (start first count lo len : Nat) : List XsaveField :=
def x87Last (a : XsaveView) : List XsaveField :=
def x87Words : XsaveField :=
def XsaveView.extent (a : XsaveView) (set : Bits 64) : Nat := a.format.extent a.cpu set
def XsaveView.looseFields (a : XsaveView) (requested : List XsaveComponent) : List XsaveField :=
end Insn
end X86
end XsaveComponent
end XsaveField
gives its top. Only the compacted layout treats MXCSR like the rest of its component.
inductive XsaveComponent
module
namespace Insn
namespace X86
namespace XsaveComponent
namespace XsaveField
open Insn
open Sem
public import X86.Msr.CetMsr
public import X86.Msr.MiscMsr
public import X86.Msr.UintrMsr
public import X86.Msr.XsaveOffsets
structure XsaveField where
structure XsaveView where
The retired MPX registers stay zero and tracing stays off. -/
variable {n : Nat}
