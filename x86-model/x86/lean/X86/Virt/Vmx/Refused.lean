-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! What an exit for a fault tells of the instruction. SDM 3C 30.2.1 and 30.2.5. -/

@[expose] public section
namespace X86

/-- Whether the program reads what it located for a write to `la`, on a path where memory is zero
and no page faults. Places located for a write lie above all others. The answer is open if the
place is read by an access of its own, or is not reached after a load was `guessed`. -/
def Prog.readsFirst {α : Type} (la : Bits 64) (guessed : Bool) : Prog α → Option Bool
  | .ask (.translate x acc) k =>
    readsFirst la guessed (k (.ok (x.toNat + if acc.stores then 2 ^ 64 else 0)))
  | .ask (.load loc) k | .ask (.rmw _ loc _) k =>
    match loc.any (· % 2 ^ 64 == la.toNat) with
    | true => if loc.contains la.toNat then none else some true
    | false => readsFirst la true (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.store _ bytes) k =>
    match bytes.loc.contains (la.toNat + 2 ^ 64) with
    | true => some false
    | false => readsFirst la guessed (k ())
  | .ask (.any _) k => readsFirst la guessed (k 0)
  | .ask (.choice _) k => readsFirst la guessed (k false)
  | .ask (.fence _) k | .ask (.persist _) k => readsFirst la guessed (k ())
