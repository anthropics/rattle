





























          g.redirected kind (s.add x (.pageFault la acc cause)) (k (.ok (g.apic + x.offset)))
        match found with
        | none => g.redirected kind s (k a)
        | some x =>
      ((a.apicOffset.map (g.redirects kind s.write acc · k)).getD (.ret none)).bind fun found =>
    !(q.touched.head? == some (g.apic + x.offset) && g.fits { x with size := q.touched.length })
    (g.vmcs.has .apicRegisters && registers.contains (offset - offset % 16))
    (Prog.forM noteWrite (s.write.filter fun _ => kind == .enter).toList).bind fun _ => .ret a
    (rest : Translation → Prog α) : Prog (Option ApicUse) :=
    .pageFault la acc (.nested { f with target.access := write })
    apicUse guessed x (k ())
    apicUse true { x.touch true loc with locks := locks } (k (Bits.ofNat (8 * loc.length) 0))
    else .ask (.choice d) fun a => g.redirected kind s (k a)
    g.redirected kind ⟨none, []⟩ (watchingAccesses .debugTrapsInexact m c r)
    if d.isProbe && g.oneElement then g.redirected kind s (k false)
    if e.reachesApic && acc.isShadow then anyOf e [.pageFault la acc .permissions] else pure e
    let locks := x.locks || loc.any (apicWindow ≤ᵇ ·)
    let write := { f.target.access with kind := .write }
    match a with
    Prog Bool :=
    Prog.forM noteWrite (s.write.filter fun x => q.written.contains (g.apic + x.offset)).toList
    raise e
    seen.isNone || acc.isShadow || (kind == .enter && x.size == 0) || g.apicWrite.isSome
    when e.reachesApic (maybe (raise e.asWrite))
    | .pageFault cause =>
    | _ => g.redirected kind s (k a)
  (g.virtualizes kind doubtful write x).bind fun b => .ret (if b then some x else none)
  /-- Places whose use was not seen ahead, with the fault that exits. -/
  [apicId, tpr, eoi, ldr, dfr, svr, esr, divider] ++ (List.range 9).map (icrLow + 16 * ·)
  deriving DecidableEq
  else (Prog.shows .apicExitsOptional).bind fun b => .ret (usual != b)
  else if kind == .numeric || (usual && unsure) then either
  else if x.size != 0 && kind == .basic then .ret true
  else m c r
  if acc.isFetch then .ret none else
  if g.vmcs.has .apicAccesses && g.vmcs.has .tprShadow then
  if x.size != 0 && !usual then .ret false
  let doubtful :=
  let idle : ApicUse := ⟨offset, 0, !acc.stores, acc.stores, false⟩
  let leaks := sends && [icrLow, icrHigh].contains (x.offset - x.offset % 16)
  let misfit := fun (x : ApicUse) => q.touched.contains (g.apic + x.offset) &&
  let sameSize := fun (y : ApicUse) => x.size == y.size || x.size == 0 || y.size == 0
  let seen := (rest (.ok (apicWindow + offset))).apicUse false idle
  let sends := g.vmcs.has .ipiVirtualization
  let size := loc.foldl (fun n a => max n (a + 1 - (apicWindow + x.offset))) x.size
  let unsure := doubtful || !g.readable x || x.locks || (!x.writes && write.isSome)
  let usual := g.fits x && write.all fun y => x.offset == y.offset && sameSize y
  let writable := !x.writes || g.offers writableRegisters x.offset || (sends && x.offset == icrLow)
  let x := seen.getD idle
  match e with
  match s.unseen.find? (misfit ·.1) with
  offset == tpr || (g.delivers && [eoi, icrLow].contains offset) ||
  onFault (g.throughApic .enter m) fun e => do
  unseen : List (ApicUse × Exception)
  version :: writableRegisters ++ (List.range 24).map (isr + 16 * ·)
  writable && (g.readable x || leaks) && x.offset % 16 + max x.size 1 ≤ᵇ 4
  write : Option ApicUse
  { x with size := size, reads := x.reads || (reads && x.size == 0 && size != 0) }
  | .ask (.any _) k => apicUse guessed x (k 0)
  | .ask (.choice _) k => apicUse guessed x (k false)
  | .ask (.choice d) k =>
  | .ask (.fence _) k | .ask (.persist _) k | .ask (.virt (.notify _)) k =>
  | .ask (.load loc) k => apicUse true (x.touch true loc) (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.platform (.portIn port)) k => apicUse guessed x (k (Bits.ofNat port.width.size.bits 0))
  | .ask (.rmw _ loc _) k =>
  | .ask (.store _ bytes) k => apicUse guessed (x.touch false bytes.loc) (k ())
  | .ask (.translate la _) k => apicUse guessed x (k (.ok la.toNat))
  | .ask (.translate la acc) k => .ask (.translate la acc) fun a =>
  | .ask q k => (g.beforeRequest s q).bind fun _ => .ask q fun a => g.redirected kind s (k a)
  | .exit _ => if guessed && x.size == 0 then none else some x
  | .exit x => .exit x
  | .load loc => loc
  | .pageFault (.nested f) => if f.reachesApic then some (f.target.address % pageBytes) else none
  | .pageFault _ _ cause => (Translation.pageFault cause).apicOffset.isSome
  | .pageFault la acc (.nested f) =>
  | .pageFault la acc _ =>
  | .repProbesTarget => true
  | .ret _ => some x
  | .ret a =>
  | .rmw _ loc _ => loc
  | .store _ bytes => bytes.loc
  | _ => []
  | _ => false
  | _ => false
  | _ => if x.size == 0 then none else some x
  | _ => none
  | _ => pure e
  | e => e
  | none =>
  | q => q.written
  | some x => .exit (.raise x.2)
  ⟨if x.writes then some x else s.write, if x.size == 0 then (x, e) :: s.unseen else s.unseen⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Accesses to the APIC-access page go to the virtual-APIC page or exit. SDM 3C 32.4. -/
/-- `numeric` ones use x87, vector, mask or tile registers. SDM 3C 32.4.4. -/
/-- A read of the place just written need not exit, and a lock may, against SDM 3C 32.4. -/
/-- A shadow stack on the controller's page may fault (Intel erratum SPR99). -/
/-- An exit may report any access of ENTER as a write. SDM 3C 30.2.1. -/
/-- An unseen use that turns out not to fit exits now. -/
/-- Either answer. Unlike `anyBool`, the first choice gives `true`. -/
/-- ENTER counts as a write to the new top of the stack. A string instruction makes no extra
/-- IPI virtualization may let the command register be read (Intel erratum SPR164). -/
/-- One operation: an instruction, an element of a string or a delivery. -/
/-- The use that goes to the virtual-APIC page, if this one does. A shadow stack, ENTER's check
/-- What an operation has sent to the virtual-APIC page so far. -/
/-- What the program does in the window, on a path where memory is zero and no page faults.
@[expose] public section
A fault tells nothing once a value was `guessed`. -/
checks of the element that reaches the page. -/
def beforeRequest (s : Redirected) (q : Req) : Prog Unit :=
def Choice.isProbe : Choice → Bool
def either : Prog Bool := (Prog.anyUpTo 1).bind fun k => .ret (k == 0)
def enterThroughApic (m : Sem Unit) : Sem Unit :=
def Exception.asWrite : Exception → Exception
def Exception.reachesApic : Exception → Bool
def fits (x : ApicUse) : Bool :=
def noteWrite (x : ApicUse) : Prog Unit := .request (.virt (.notify (.writesApic x.offset)))
def offers (registers : List Nat) (offset : Nat) : Bool :=
def Prog.apicUse {α : Type} (guessed : Bool) (x : ApicUse) : Prog α → Option ApicUse
def readable (x : ApicUse) : Bool := !x.reads || g.offers readableRegisters x.offset
def readableRegisters : List Nat :=
def redirected (g : VmxGuest) (kind : Operation) (s : Redirected) : Prog α → Prog α
def Redirected.add (s : Redirected) (x : ApicUse) (e : Exception) : Redirected :=
def redirects (kind : Operation) (write : Option ApicUse) (acc : Access) (offset : Nat)
def Req.touched : Req → Loc
def Req.written : Req → Loc
def throughApic (kind : Operation) (m : Sem Unit) : Sem Unit := fun c r =>
def Translation.apicOffset : Translation → Option Nat
def Virt.ApicUse.touch (x : ApicUse) (reads : Bool) (loc : Loc) : ApicUse :=
def Virt.orSpurious (e : Exception) : Sem Exception :=
def virtualizes (kind : Operation) (doubtful : Bool) (write : Option ApicUse) (x : ApicUse) :
def writableRegisters : List Nat :=
end VmxGuest
end X86
inductive Operation | basic | numeric | enter | other
module
namespace VmxGuest
namespace X86
of the new top and the delivery of a fault that follows a write may exit. -/
open Sem Virt VirtualApic
public import X86.Virt.Vmx.Event
structure Redirected where
variable {α : Type} (g : VmxGuest)
