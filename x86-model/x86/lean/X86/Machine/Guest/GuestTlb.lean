




































             nested := g.nested.map (·.settle site) }
           nested := g.nested.filter fun w => !w.droppedBy v }
      g.nested.any fun w => w.owner.sameKey root.owner && w.owner != root.owner
      if w.permissions.accessed && page.writeBack then some (some w, w.target page a) else none
      setsFlag r (g.nestedAccesses cpu r (.linear la acc)))
    && ((w.next cpu r la e).unmarked r acc ||
    ((g.walks r).targets r la).map fun x => (some x.1, x.2)
    (e : PageEntry) : Bool :=
    (g.hostAddresses r x.2).map fun y => (WalkPair.mk x.1 y.1, y.2)
    (g.lookup r x.address).filterMap fun w => (w.serves x).map fun page => e.moved (w.target page)
    (if g.logFull r && w.lacksFlag (x.asWrite r) then some .logFull else none)
    (kept.reread r).adopt (NestedWalk.root r)
    (NestedWalk.root r).any fun root =>
    ++ (g.nestedAccesses cpu r (.linear la acc)).flatMap fun x => g.nestedEntries r x.target.address
    [{ target := ⟨a, ⟨kind, .implicit, .b64⟩, .direct, writeBackType⟩, final := true }]
    else []
    else [{ target := ⟨la.toNat, acc, .page true true true, writeBackType⟩, final := true }]
    if needs.any (·.target.address == (e.tableAccess r).address) then (g.places r e).map some
    if r.cr0.pg then needs ++ tableWrites r needs
    if r.inGuest then g.setWalks r ((g.walks r).change r (.addPdptes top)) else g
    let kept := ((g.followApic r).drop r .dropPdptes).drop r .dropFailedWalks
    let needs := ((g.walks r).lookup r la).filterMap (·.nestedAccess cpu r la acc)
    List (PAddr × PageLevel) :=
    match w.result with
    match w.result with
    Option MemEvent → List (Option MemEvent)
    Option NestedFaultCause :=
    { g with linear := g.linear.map fun x => (x.1, x.1.settle x.2 r site)
    { x.1 with apicPage := r.owner.apicPage } == r.owner && !x.2.endsOnApic r
    | .page page =>
    | .table table => some (w.entryAddress table a, w.level)
    | _ => none
    | _ => none
    ⟨x.target.asWrite r, false⟩
  ((g.walks r).entries r la).flatMap (fun x => (g.hostAddresses r x.1).map fun y => (y.2, x.2))
  (g.current r).filter (·.covers a)
  (g.lookup r a).filterMap fun w =>
  (g.nestedAccesses cpu r q).map (·.target.asWrite r)
  (if r.cr0.pg then paged else [(none, la.toNat)]).flatMap fun x =>
  (needs.filter fun x => x.target.purpose.isTable && setsFlag r needs).map fun x =>
  (NestedWalk.root r).toList.flatMap fun root => (root :: g.nested).filter (·.owner == root.owner)
  (r.space.bind (·.logRoom)).any (· ≤ᵇ g.log.length)
  (w.faultCause x site).or
  /-- The pages marked dirty since the entry, latest first, if the host logs them. -/
  else []
  else if r.cr0.pg then g.apply r v else (g.apply r v).setWalks r [Walk.root r]
  else { g with log := (x.address - x.address % pageBytes) :: g.log }
  g.linear.any (fun x => x.1.sameKey r.owner && x.1 != r.owner) ||
  g.setWalks r ((g.walks r).change r .newControls)
  if !r.inGuest then { g.apply r v with log := [] }
  if page.dirty || (r.space.bind (·.logRoom)).isNone then g
  if r.holdsPdptes then (List.range 4).map fun k => .ofPdpte r (entries.getD k 0#64) k
  if r.nested.isNone then [(none, a)] else (g.lookup r a).filterMap fun w =>
  if r.nested.isNone then [e] else
  if w.owner.isEpt then g.marksBelow r w else w.permissions.accessed
  isRam a && sources.any ((g.walks r).executable (fun _ => true) r)
  let entries := (r.space.map (·.pdptes)).getD []
  let kept := t.filter fun w => !(r.holdsPdptes && w.pinned r)
  let moves := fun (x : WalkOwner × Walk) =>
  let paged : List (Option Walk × PAddr) :=
  let sources := if r.nested.isNone then [a] else (g.current r).filterMap (·.source a)
  let x := e.tableAccess r
  linear : List (WalkOwner × Walk)
  log : List PAddr
  nested : List NestedWalk
  pdpteWalks r ++ (g.linear.filter (·.1 == r.owner)).map (·.2)
  r.usesEpt && needs.any fun x => !x.final && !x.target.purpose.isTable
  w.permissions.accessed && !g.logFull r
  w.permissions.accessed && w.level != .paePdpt
  { g with linear := g.linear.filter fun x => !x.1.drops x.2 r v
  { g with linear := g.linear.map fun x => if moves x then (r.owner, x.2) else x }
  { g with linear := kept.map (fun w => (r.owner, w)) ++ g.linear.filter (·.1 != r.owner) }
  | .addPdptes top =>
  | .faulted la acc => if r.inGuest then g.setWalks r ((g.walks r).afterFault r la acc) else g
  | .linear la acc =>
  | .newControls => (g.drop r .newControls).reread r
  | .physical a kind =>
  | .settle site =>
  | .vmEntry =>
  | none => [none]
  | none => g
  | some e =>
  | some root => { g with nested := g.nested.map (·.adopted root.owner) }
  | v => g.drop r v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Cached translations of guests. Walks of a guest's own tables follow the rules of `Tlb` and
/-- After a change of the APIC-access page walks pass to the new owner, but for those that end on
/-- As `marksBelow`, but AMD sets accessed flags even while the log is full. APM 2 15.25.15. -/
/-- As `Tlb.entries`, in both tables. -/
/-- Flags are set from the top down, and not while the log is full. SDM 3C 31.3.6. -/
/-- One walk stands for what a guest caches while its paging is off. -/
/-- Something is held under the current ASID or root that was made in another mode.
/-- The accesses for which a page of the second table may be marked dirty. -/
/-- The cacheable addresses at which a guest-physical one may lie. -/
/-- The walks of the running guest. -/
/-- Under EPT, the guest's entry for a page lacks a flag. To set it, Intel's processors write to
/-- Where an access to a guest's table may land. -/
@[expose] public section
def accessesBelow (g : GuestTlb) (r : Paging) (w : NestedWalk) : Bool :=
def add (g : GuestTlb) (w : NestedWalk) : GuestTlb := { g with nested := w :: g.nested }
def adopt (g : GuestTlb) : Option NestedWalk → GuestTlb
def apply (g : GuestTlb) (r : Paging) : TlbOp → GuestTlb
def change (g : GuestTlb) (r : Paging) (v : TlbOp) : GuestTlb :=
def clashes (g : GuestTlb) (r : Paging) : Bool :=
def current (g : GuestTlb) (r : Paging) : List NestedWalk :=
def drop (g : GuestTlb) (r : Paging) (v : TlbOp) : GuestTlb :=
def empty : GuestTlb := ⟨[], [], []⟩
def entries (g : GuestTlb) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) :
def executable (g : GuestTlb) (isRam : PAddr → Bool) (r : Paging) (a : PAddr) : Bool :=
def faultCause (g : GuestTlb) (r : Paging) (w : NestedWalk) (x : GuestAccess) (site : GuestUse) :
def followApic (g : GuestTlb) (r : Paging) : GuestTlb :=
def hostAddresses (g : GuestTlb) (r : Paging) (a : PAddr) : List (Option NestedWalk × PAddr) :=
def logFull (g : GuestTlb) (r : Paging) : Bool :=
def logging (g : GuestTlb) (r : Paging) (x : GuestAccess) (page : Page) : GuestTlb :=
def lookup (g : GuestTlb) (r : Paging) (a : PAddr) : List NestedWalk :=
def marksBelow (g : GuestTlb) (r : Paging) (w : NestedWalk) : Bool :=
def mustWrite (g : GuestTlb) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (w : Walk)
def nestedAccesses (g : GuestTlb) (cpu : CpuModel) (r : Paging) : Lookup → List NestedAccess
def nestedEntries (g : GuestTlb) (r : Paging) (a : PAddr) : List (PAddr × PageLevel) :=
def pdpteWalks (r : Paging) : Tlb :=
def places (g : GuestTlb) (r : Paging) (e : MemEvent) : List MemEvent :=
def placesOf (g : GuestTlb) (r : Paging) (needs : List NestedAccess) :
def reread (g : GuestTlb) (r : Paging) : GuestTlb :=
def setsFlag (r : Paging) (needs : List NestedAccess) : Bool :=
def setWalks (g : GuestTlb) (r : Paging) (t : Tlb) : GuestTlb :=
def tableWrites (r : Paging) (needs : List NestedAccess) : List NestedAccess :=
def targets (g : GuestTlb) (r : Paging) (la : Bits 64) : List (WalkPair × PAddr) :=
def uses (g : GuestTlb) (cpu : CpuModel) (r : Paging) (q : Lookup) : List GuestAccess :=
def walks (g : GuestTlb) (r : Paging) : Tlb :=
end GuestTlb
end X86
entry built from it must go. After a fault in the second table the walks stay, but they do not
every table on the way. -/
hold guest-physical addresses; each use of such an address goes through a held walk of the second
module
namespace GuestTlb
namespace X86
public import X86.Machine.Guest.GuestWalk
refuse the same use again. SDM 3C 31.4, APM 2 15.16. -/
SDM 3C 31.4.3.4, APM 2 15.16. -/
structure GuestTlb where
table. A pair stands for an entry that chips cache combined, so a walk is dropped only when every
the new page. SDM 3C 31.4.3.3, 31.4.3.4 and 32.4.5. -/
