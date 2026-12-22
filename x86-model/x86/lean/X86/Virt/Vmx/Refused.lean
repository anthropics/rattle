







      .ask (.virt (.notify (.refused next none))) fun _ => .exit (.raise e)
      .exit (.raise (.pageFault la acc (.nested f)))
    .ask (.virt (.notify (.refused next (whole.readsFirst la false)))) fun _ =>
    else .exit (.raise e)
    if e.tellsLength then
    match bytes.loc.contains (la.toNat + 2 ^ 64) with
    match loc.any (· % 2 ^ 64 == la.toNat) with
    readsFirst la guessed (k (.ok (x.toNat + if acc.stores then 2 ^ 64 else 0)))
    | false => readsFirst la guessed (k ())
    | false => readsFirst la true (k (Bits.ofNat (8 * loc.length) 0))
    | true => if loc.contains la.toNat then none else some true
    | true => some false
  let prog := m c r
  prog.notingReads r.rip prog
  | .ask (.any _) k => readsFirst la guessed (k 0)
  | .ask (.choice _) k => readsFirst la guessed (k false)
  | .ask (.fence _) k | .ask (.persist _) k => readsFirst la guessed (k ())
  | .ask (.load loc) k | .ask (.rmw _ loc _) k =>
  | .ask (.store _ bytes) k =>
  | .ask (.translate x acc) k =>
  | .ask q k => .ask q fun a => notingReads whole next (k a)
  | .divideError | .boundRange | .invalidTss _ | .segmentNotPresent _ | .stackFault _
  | .exit (.raise (.pageFault la acc (.nested f))) =>
  | .exit (.raise e) =>
  | .generalProtection _ | .pageFault _ _ _ | .x87Error | .alignmentCheck _ | .simdError => true
  | .ret _ => if guessed then none else some false
  | _ => false
  | _ => none
  | t => t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What an exit for a fault tells of the instruction. SDM 3C 30.2.1 and 30.2.5. -/
/-- An exit for the fault reports the length of the instruction. -/
/-- The same program, which says where the instruction ends before such faults, and before a nested
/-- Whether the program reads what it located for a write to `la`, on a path where memory is zero
@[expose] public section
and no page faults. Places located for a write lie above all others. The answer is open if the
def Exception.tellsLength : Exception → Bool
def Prog.notingReads {α : Type} (whole : Prog α) (next : Bits 64) : Prog α → Prog α
def Prog.readsFirst {α : Type} (la : Bits 64) (guessed : Bool) : Prog α → Option Bool
def Virt.notingReads (m : Sem Unit) : Sem Unit := fun c r =>
end X86
fault what `whole` does at the address. -/
module
namespace X86
place is read by an access of its own, or is not reached after a load was `guessed`. -/
public import X86.Sem.Sem
