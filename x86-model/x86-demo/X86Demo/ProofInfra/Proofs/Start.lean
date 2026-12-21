































      = .live := by
      Elf.Segment.pageEnd]
      g.contains (la + k) = true ∧ g.byte x.program.file (la + k) = b) :
    (allowed : m.allows kind = true) :
    (by simp [alone])
    (fixed : space.lookup .write la = none) : space.footprint.allows .execute a := by
    (fixed : x.program.base = 0) {g : Elf.Segment} {bytes : List Byte}
    (found : space.lookup .execute la = some a)
    (grants : x.MappedAs la writable executable) (apart : x.pages.space.Apart)
    (member : g ∈ x.program.elf.segments) (readable : g.readable = true)
    (output : 1 ∈ launch.descriptors) :
    (part : ∀ k b, bytes[k]? = some b →
    (refused : m.allows kind = false) : space.lookup kind la = none := by
    (static : e.interpreter = none) :
    (use : usable g.writable g.executable kind = true)
    (use : usable writable executable kind = true) :
    (x.state boot launch).Has 0 n := by
    (x.state boot launch).Plain 0 := by
    Alone y ⟨x.machine boot launch, w, []⟩ 0 (x.machine boot launch).view where
    exact ⟨_, found, AddressSpace.allows_execute apart found refused⟩
    exact ⟨_, found, AddressSpace.allows_write found⟩
    FdTable.closers]
    FdTable.finish, Table.get_ofFn, live, FdState.unless, small, FdTable.mayBeClosed,
    generalize launch.descriptors = l at given
    have found := AddressSpace.address_allowed (kind := .execute) mapped runs
    have found := AddressSpace.address_allowed (kind := .write) mapped use
    have refused := AddressSpace.address_refused (kind := .write) mapped (Bool.not_inj fixed)
    have ⟨runs, fixed⟩ := Bool.and_eq_true_iff.1 use
    i = none := by
    induction given <;> simp_all [Table.get_set]
    inherited, has output (by decide)⟩
    PointsTo x.pages.space x.pages.space.footprint x.contents kind la bytes := by
    s.kernel.space.Apart := by
    Sees f (.initial m) i m where
    space.footprint.allows .write a :=
    space.lookup kind la = some (m.frame * pageBytes + la % pageBytes) := by
    true := by
    ∃ a, x.pages.space.lookup kind la = some a ∧ x.pages.space.footprint.allows kind a := by
    ∃ m, space.get (la / pageBytes) = some m ∧ m.frame * pageBytes + la % pageBytes = a :=
  (∃ la, space.lookup .execute la = some a) ∧ ∀ la, space.lookup .write la ≠ some a
  all_goals simp_all
  buffered := nofun
  cases AddressSpace.address_unique found found'
  cases apart _ _ _ _ _ found written
  cases fixed.symm.trans written
  cases i with
  cases sigismember _ k <;> repeat' split
  code := space.IsCode
  copies := nofun
  drained _ _ := rfl
  exact ⟨_, found, held.trans value, allowed⟩
  exact ⟨by omega, by omega⟩
  fun _ code => ⟨trivial, fun other => other code⟩
  have actions : (x.state boot launch).actions = launch.actions := rfl
  have filled : f.size ≠ 0 := by omega
  have found' := AddressSpace.address_allowed (kind := .read) promised rfl
  have live : (launch.descriptors.foldr (fun n t => t.set n FdState.live) (Table.const .free)).get n
  have mapped : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
  have page := (w.privateApart 0 0 _ _ y y' held held' (by omega)).resolve_right
  have promised : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
  have ⟨_, mapped, held, _⟩ := l.segments g (la + k) member covered
  have ⟨a, found, allowed⟩ := MappedAs.address ⟨_, mapped⟩ apart use
  have ⟨covered, value⟩ := part k b at_k
  have ⟨frame, mapped⟩ := grants
  have ⟨m', mapped', e'⟩ := AddressSpace.mapping_of_address found'
  have ⟨m, mapped, e⟩ := AddressSpace.mapping_of_address found
  have ⟨m, mapped, e⟩ := Option.map_eq_some_iff.1 found
  have ⟨y', held', _⟩ := State.held mapped'
  have ⟨y, held, _⟩ := State.held mapped
  intro kind kind' la la' a found found'
  kernel := rfl
  match kind with
  mem := sees_initial
  omega
  others _ other := Threads.get_past (Nat.pos_of_ne_zero other)
  refine ⟨fun k b at_k => ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k => ?_, nofun, rfl, rfl, rfl, unfiltered, rfl, rfl,
  refine ⟨⟨la, found⟩, fun other written => ?_⟩
  rfl
  rfl
  running := rfl
  rw [Elf.Segment.contains, Bool.and_eq_true, leb_iff, ltb_iff, Elf.Segment.pageStart,
  rw [fixed, Nat.zero_add] at mapped held
  rw [lookup, mapped, Option.filter_some, if_pos allowed]
  rw [lookup, mapped, Option.filter_some, refused]
  rw [readable] at mapped
  same _ _ := rfl
  simp [Elf.Segment.byte, codeSegment, filled]
  simp [State.Has, State.since, State.fdState, state, FdTable.since, FdTable.of, FdTable.steady,
  simp only [State.disposition, actions, Launch.actions, Table.get_ofFn]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  stable _ := True
  trace := rfl
  unfold pageBytes
  unfold pageBytes at *
  unfold State.Inherits State.fdInfo
  writable a := ¬ space.IsCode a
  {i : Option Image} {x : ProcessImage}
  | .execute =>
  | .execute => executable && !writable
  | .read => exact ⟨_, AddressSpace.address_allowed mapped use, trivial⟩
  | .read => true
  | .shadowRead | .shadowWrite => false
  | .write =>
  | .write => writable
  | none => rfl
  | some _ => exact absurd links.1 (by simp [static])
  ⟨m, Option.eq_some_of_filter_eq_some mapped, e⟩
  ⟨s.kernel, s.mem.contents, []⟩
  ⟨trivial, fun code => code.2 la found⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## A file that is all code -/
/-! What the first thread of a loaded process owns and sees. -/
/-- A byte that can be executed but not written. -/
/-- The accesses we use in a segment with these flags. Writable code is not run. -/
/-- The rights of a thread that is alone. -/
@[expose] public section
def AddressSpace.footprint (space : AddressSpace) : Footprint where
def AddressSpace.IsCode (space : AddressSpace) (a : PAddr) : Prop :=
def codeSegment (f : File) : Elf.Segment := ⟨0x400000, f.size, 0, f.size, true, false, true⟩
def usable (writable executable : Bool) : AccessKind → Bool
def UserMachine.view (s : UserMachine interface κ) : View interface κ :=
end Linux
end ProcessImage
end X86.User
module
namespace Linux
namespace ProcessImage
namespace X86.User
open Linux
public import X86Demo.ProofInfra.Proofs.Calls
public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Tidy
theorem AddressSpace.address_allowed {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
theorem AddressSpace.address_refused {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
theorem AddressSpace.allows_execute (apart : space.Apart)
theorem AddressSpace.allows_write (found : space.lookup .write la = some a) :
theorem AddressSpace.footprint_valid : space.footprint.Valid :=
theorem AddressSpace.mapping_of_address (found : space.lookup kind la = some a) :
theorem alone (y : Footprint) (w : ω) :
theorem code_byte (within : k < f.size) : (codeSegment f).byte f (0x400000 + k) = f.get k := by
theorem covers_offset {g : Elf.Segment} (within : k < g.memSize) : g.contains (g.addr + k) =
theorem has {n} (given : n ∈ launch.descriptors) (small : n < 2 ^ 31) :
theorem inherited (n : Nat) : (x.state boot launch).Inherits 0 n := by
theorem Launch.InterpreterFor.static (links : launch.InterpreterFor e i)
theorem plain (unfiltered : launch.seccomp.Passes .write ∧ launch.seccomp.Passes .exit_group)
theorem ProcessImage.MappedAs.address {writable executable : Bool}
theorem ready : (x.machine boot launch).threads.get 0 = .ready x.regs := rfl
theorem sees_initial {f : Footprint} {m : Contents} {i : Agent Nat} :
theorem Valid.holds (l : x.Valid boot f launch) (apart : x.pages.space.Apart)
theorem WellFormed.spaceApart (w : WellFormed s) (alone : s.kernel.shared = .const false) :
variable {f : File} {k : Nat}
variable {s : UserMachine interface State} {boot : Boot} {f : File} {e : Elf} {launch : Launch}
variable {κ ω : Type} {space : AddressSpace} {kind : AccessKind} {la : Nat} {a : PAddr}
