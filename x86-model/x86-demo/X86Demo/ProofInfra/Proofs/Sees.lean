-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Lent
public import X86Demo.ProofInfra.Follows

/-! Memory as the only agent with buffered stores sees it. -/

@[expose] public section
namespace X86.User
variable {p : Profile} {f : Footprint} {m m' : Memory Nat} {i : Agent Nat}
  {seen : Contents}

theorem Footprint.Same.write {t : Contents} (same : f.Same seen t) (bytes : Bytes) :
    f.Same (seen.write bytes) (t.write bytes) := by
  intro a stable
  rw [Contents.get_write, Contents.get_write, same a stable]

theorem Footprint.Valid.code_write (valid : f.Valid) {bytes : Bytes} (writes : f.Writes bytes.loc)
    {a} (code : f.code a) : (seen.write bytes).get a = seen.get a := by
  rw [Contents.get_write]
  exact written_outside fun inside => (valid a code).2 (writes a inside)

theorem AllCopies.drop {P} (all : AllCopies P m.prefetched) (drops) :
    AllCopies P (dropPrefetched m drops).prefetched
  | .processor _, x, held => all _ x (List.mem_filter.1 held).1
  | .device _, x, held => all _ x held

namespace Sees
variable (sees : Sees f m i seen)
include sees

theorem internal {a} (step : m.Internal p a m') : Sees f m' i seen := by
  have own : a = i := Decidable.byContradiction fun other =>
    nomatch (busy_of_internal step).symm.trans (sees.drained a other)
  subst own
  have same := step.seenBy ▸ sees.same
  have copies := AllCopies.internal sees.copies step
  cases step with
  | propagate older e newer queue =>
    refine ⟨fun b other => ?_, fun e held => sees.buffered e ?_, same, copies⟩
    · exact (drained_setQueue other).trans (sees.drained b other)
    · rw [queue_setQueue, List.mem_append] at held
      rw [queue, List.mem_append]
      exact held.imp_right (.tail _)
  | repeatStore => exact ⟨sees.drained, sees.buffered, same, copies⟩

theorem setPrefetched {a copies}
    (kept : ∀ x, x ∈ copies → x ∈ m.prefetched.get a) : Sees f (m.setPrefetched a copies) i seen :=
  ⟨sees.drained, sees.buffered, sees.same,
    AllCopies.set sees.copies fun x held => sees.copies a x (kept x held)⟩

theorem dropCopies {drops} : Sees f (dropPrefetched m drops) i seen :=
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.drop sees.copies drops⟩

theorem noteWrites (kind) (loc : Loc) : Sees f (m.noteWrites i kind loc) i seen :=
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.note sees.copies kind loc⟩

theorem load {w loc} {v : Bits w} (size : w = 8 * List.length loc)
    (served : m.Serve p i (.load (Loc.place loc v)) m') :
    v = (m.view i).read w loc ∧ Sees f m' i seen := by
  cases served with
  | load _ _ current => exact ⟨(Contents.holds_place size).1 current, sees⟩

variable (valid : f.Valid)
include valid

/-- Every agent sees the same code. -/
theorem code (a) {b} (code : f.code b) : (m.view a).get b = seen.get b := by
  rw [← sees.same b (valid b code).1]
  by_cases own : a = i
  · rw [own]
  · rw [Memory.seenBy_drained (sees.drained a own)]
    exact (seenBy_free fun e held inside => (valid b code).2 (sees.buffered e held b inside)).symm

theorem free (a) {b} (code : f.code b) : ∀ e ∈ m.buffer.get a, b ∉ e.bytes.loc := by
  by_cases own : a = i
  · exact fun e held inside => (valid b code).2 (sees.buffered e (own ▸ held) b inside)
  · rw [Memory.drained_iff.1 (sees.drained a own)]
    nofun

theorem addCopy {a b} : Sees f (m.addPrefetched a b) i seen :=
