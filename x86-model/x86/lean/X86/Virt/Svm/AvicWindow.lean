-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.VirtualApic

/-! A guest's accesses to its APIC page go to the backing page instead. APM 2 15.29.3. -/

@[expose] public section
namespace X86.Virt
open Sem
variable {α : Type}

def toWindow : Translation → Translation
  | .pageFault (.nested f) =>
    if f.reachesApic then .ok (apicWindow + f.target.address % pageBytes)
    else .pageFault (.nested f)
  | a => a

/-- The place is in the window, but no register starts there. APM 2 16.3.2. -/
def offRegister : Translation → Bool
  | .ok a => apicWindow ≤ᵇ a && (a % 16 != 0 || a % pageBytes == 0)
  | _ => false

def fromWindow (page : VirtualApic) (loc : Loc) : Loc := loc.map (· % pageBytes + page)

def windowUse (loc : Loc) (reads writes : Bool) (t : Prog α) : Option (ApicUse × Prog α) :=
  if loc.all (· <ᵇ apicWindow) then none else
    some (⟨loc.headD 0 % pageBytes, loc.length, reads, writes, reads && writes⟩,
      if loc.all (apicWindow ≤ᵇ ·) then t else .exit (.stuck .system))

/-- The request, moved to `page`, if it names the window. A load may have been read ahead. -/
def inWindow (page : VirtualApic) : (q : Req) → Option (ApicUse × Prog q.Ans)
  | .load loc => windowUse loc true false
    (.ask (.virt (.isRam ((fromWindow page loc).headD 0))) fun _ =>
      .ask (.load (fromWindow page loc)) fun v => .ret (Bits.zext _ v))
  | .store kind bytes => windowUse bytes.loc false true
