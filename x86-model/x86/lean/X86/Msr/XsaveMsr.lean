













      { r with tiles := r.tiles.withRows t (.ofFn fun i => rows.getD i.toNat 0#512) }
    (Sem.forM forgetTile ((List.range 8).map fun i => ⟨Bits.ofNat 3 i⟩))
    gpIf (!Bits.subsetOf v c.disableable)
    let rows ← Sem.mapM (fun _ => anyBits 512) (List.range 16)
    modifyRegs fun r =>
    stuckUnless (Bits.subsetOf v tileDataOnly)
  .serializing (reg.implemented ·) (fun r => pure (reg.read r)) reg.write
  [(0x1C4#32, xfd), (0x1C5#32, xfdErr), (0xDA0#32, xss)].lookup index
  let old := ((← regs).tiles.tile.get t).row
  match reg with
  modifyRegs fun r => { r with xfd := v }
  reg.admit (← cpu) v
  when (!Bits.subsetOf (← regs).xfd v)
  when ((List.range 16).any fun i => old.get (Bits.ofNat 4 i) != 0#512) do
  | xfd => do
  | xfd => r.xfd
  | xfd => setDisabled v
  | xfd | xfdErr => c.has .xfd
  | xfdErr => gpIf (!Bits.subsetOf v c.disableable)
  | xfdErr => modifyRegs fun r => { r with xfdErr := v }
  | xfdErr => r.xfdErr
  | xss => c.has .xsaves
  | xss => gpIf (!Bits.subsetOf v c.supervisorComponents)
  | xss => modifyRegs fun r => { r with xss := v }
  | xss => r.xss
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that enable and disable state components. SDM 1 13.3 and 13.14. -/
/-- A tile that holds data while disabled is undefined once enabled again. SDM 1 19.2. -/
/-- The manuals describe disabling for tile data only. -/
@[expose] public section
def admit (c : CpuModel) (v : Bits 64) : XsaveMsr → Sem Unit
def forgetTile (t : TReg) : Sem Unit := do
def implemented (c : CpuModel) : XsaveMsr → Bool
def ofIndex (index : Bits 32) : Option XsaveMsr :=
def read (r : Regs) : XsaveMsr → Bits 64
def setDisabled (v : Bits 64) : Sem Unit := do
def spec (reg : XsaveMsr) : MsrSpec :=
def write (reg : XsaveMsr) (v : Bits 64) : Sem Unit := do
end X86.Insn
end XsaveMsr
inductive XsaveMsr | xss | xfd | xfdErr
module
namespace X86.Insn
namespace XsaveMsr
open Sem
public import X86.Msr.MsrSpec
public import X86.Msr.XsaveOffsets
