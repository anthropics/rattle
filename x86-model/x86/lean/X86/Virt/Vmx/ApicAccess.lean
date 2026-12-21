-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Event

/-! Accesses to the APIC-access page go to the virtual-APIC page or exit. SDM 3C 32.4. -/

@[expose] public section
namespace X86
open Sem Virt VirtualApic

def Virt.ApicUse.touch (x : ApicUse) (reads : Bool) (loc : Loc) : ApicUse :=
  let size := loc.foldl (fun n a => max n (a + 1 - (apicWindow + x.offset))) x.size
  { x with size := size, reads := x.reads || (reads && x.size == 0 && size != 0) }

/-- What the program does in the window, on a path where memory is zero and no page faults.
A fault tells nothing once a value was `guessed`. -/
def Prog.apicUse {α : Type} (guessed : Bool) (x : ApicUse) : Prog α → Option ApicUse
  | .ask (.translate la _) k => apicUse guessed x (k (.ok la.toNat))
  | .ask (.load loc) k => apicUse true (x.touch true loc) (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.rmw _ loc _) k =>
    let locks := x.locks || loc.any (apicWindow ≤ᵇ ·)
    apicUse true { x.touch true loc with locks := locks } (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.store _ bytes) k => apicUse guessed (x.touch false bytes.loc) (k ())
  | .ask (.any _) k => apicUse guessed x (k 0)
  | .ask (.choice _) k => apicUse guessed x (k false)
  | .ask (.platform (.portIn port)) k => apicUse guessed x (k (Bits.ofNat port.width.size.bits 0))
  | .ask (.fence _) k | .ask (.persist _) k | .ask (.virt (.notify _)) k =>
    apicUse guessed x (k ())
  | .ret _ => some x
  | .exit _ => if guessed && x.size == 0 then none else some x
  | _ => if x.size == 0 then none else some x

def Translation.apicOffset : Translation → Option Nat
  | .pageFault (.nested f) => if f.reachesApic then some (f.target.address % pageBytes) else none
  | _ => none

def Exception.reachesApic : Exception → Bool
  | .pageFault _ _ cause => (Translation.pageFault cause).apicOffset.isSome
  | _ => false

/-- A shadow stack on the controller's page may fault (Intel erratum SPR99). -/
def Virt.orSpurious (e : Exception) : Sem Exception :=
  match e with
  | .pageFault la acc _ =>
    if e.reachesApic && acc.isShadow then anyOf e [.pageFault la acc .permissions] else pure e
  | _ => pure e

def Exception.asWrite : Exception → Exception
  | .pageFault la acc (.nested f) =>
    let write := { f.target.access with kind := .write }
    .pageFault la acc (.nested { f with target.access := write })
  | e => e

def Choice.isProbe : Choice → Bool
  | .repProbesTarget => true
  | _ => false

def Req.written : Req → Loc
  | .store _ bytes => bytes.loc
  | .rmw _ loc _ => loc
  | _ => []

def Req.touched : Req → Loc
  | .load loc => loc
  | q => q.written

/-- What an operation has sent to the virtual-APIC page so far. -/
structure Redirected where
  write : Option ApicUse
  /-- Places whose use was not seen ahead, with the fault that exits. -/
  unseen : List (ApicUse × Exception)

def Redirected.add (s : Redirected) (x : ApicUse) (e : Exception) : Redirected :=
  ⟨if x.writes then some x else s.write, if x.size == 0 then (x, e) :: s.unseen else s.unseen⟩

namespace VmxGuest
variable {α : Type} (g : VmxGuest)

def writableRegisters : List Nat :=
  [apicId, tpr, eoi, ldr, dfr, svr, esr, divider] ++ (List.range 9).map (icrLow + 16 * ·)

def readableRegisters : List Nat :=
  version :: writableRegisters ++ (List.range 24).map (isr + 16 * ·)

def offers (registers : List Nat) (offset : Nat) : Bool :=
