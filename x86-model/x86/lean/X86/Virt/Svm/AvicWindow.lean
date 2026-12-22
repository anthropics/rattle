










      .ask (.load (fromWindow page loc)) fun v => .ret (Bits.zext _ v))
      fun v => .ret (Bits.zext _ v))
      if loc.all (apicWindow ≤ᵇ ·) then t else .exit (.stuck .system))
      match offRegister (toWindow a) with
      redirected page admit (uses ++ [x.1]) (k a)
      | false => redirected page admit uses (k (toWindow a))
      | true => .exit (.stuck .system)
    (.ask (.rmw who (fromWindow page loc) fun x => Bits.zext _ (f (Bits.zext _ x)))
    (.ask (.virt (.isRam ((fromWindow page loc).headD 0))) fun _ =>
    (m : Sem Unit) : Sem (List ApicUse) := do
    (Prog.request (.store kind (bytes.map fun x => (x.1 % pageBytes + page, x.2))))
    (uses : List ApicUse) : Prog α → Prog (α × List ApicUse)
    .ask (.translate la acc) fun a =>
    else .pageFault (.nested f)
    if f.reachesApic then .ok (apicWindow + f.target.address % pageBytes)
    match inWindow page q with
    regs
    some (⟨loc.headD 0 % pageBytes, loc.length, reads, writes, reads && writes⟩,
    watchingAccesses .debugTrapsInexact m
    | none => .ask q fun a => redirected page admit uses (k a)
    | some x => (admit x.1).bind fun _ => x.2.bind fun a =>
  if loc.all (· <ᵇ apicWindow) then none else
  let ask := fun x => ((admit x).run c r).bind fun _ => .ret ()
  let c ← cpu
  let prog ← detach do
  let r ← regs
  let x ← lift (redirected page ask [] prog)
  modifyRegs fun _ => x.1
  pure x.2
  | .ask (.translate la acc) k =>
  | .ask q k =>
  | .exit x => .exit (if uses.any (·.writes) then .stuck .system else x)
  | .load loc => windowUse loc true false
  | .ok a => apicWindow ≤ᵇ a && (a % 16 != 0 || a % pageBytes == 0)
  | .pageFault (.nested f) =>
  | .ret a => .ret (a, uses)
  | .rmw who loc f => windowUse loc true true
  | .store kind bytes => windowUse bytes.loc false true
  | _ => false
  | _ => none
  | a => a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A guest's accesses to its APIC page go to the backing page instead. APM 2 15.29.3. -/
/-- Each access is put to `admit`. A fault after a write is not modelled. -/
/-- Run an instruction whose accesses to the controller go to `page`, and return them. -/
/-- The place is in the window, but no register starts there. APM 2 16.3.2. -/
/-- The request, moved to `page`, if it names the window. A load may have been read ahead. -/
@[expose] public section
def fromWindow (page : VirtualApic) (loc : Loc) : Loc := loc.map (· % pageBytes + page)
def inWindow (page : VirtualApic) : (q : Req) → Option (ApicUse × Prog q.Ans)
def offRegister : Translation → Bool
def redirected (page : VirtualApic) (admit : ApicUse → Prog Unit)
def throughApicPage (page : VirtualApic) (admit : ApicUse → Sem Unit)
def toWindow : Translation → Translation
def windowUse (loc : Loc) (reads writes : Bool) (t : Prog α) : Option (ApicUse × Prog α) :=
end X86.Virt
module
namespace X86.Virt
open Sem
public import X86.Virt.VirtualApic
variable {α : Type}
