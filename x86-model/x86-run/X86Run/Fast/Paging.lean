-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.View

/-! Translation through a held page, a whole walk at once, and a whole instruction at once. -/
namespace X86.Fast
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {r : Regs} {la : Bits 64} {acc : Access} {w : Walk} {a : Nat}

def paged (r : Regs) : Bool := r.cr0.pg && (r.efer.lma && !r.virt.inGuest)

theorem paged_host (on : paged r = true) : r.virt.inGuest = false := by simp_all [paged]

def serves (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Bool :=
  match w.result with
  | .page page =>
    w.dropped.isEmpty && (page.dirty || !acc.needsDirty) && w.covers r.paging la &&
      w.permits r.paging acc
  | _ => false

def address (isRam : PAddr → Bool) (la : Bits 64) (w : Walk) : Translation :=
  match w.result with
  | .page page => w.address page isRam la
  | _ => .unmodelled

/-- The newest held page that serves the access. -/
def held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) : Option Walk :=
  let low := la.toNat % 2 ^ r.cr4.linearBits
  if paged r then t.find? fun w => w.tag == low >>> w.level.shift && serves r la acc w else none

structure Held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Prop where
  paged : paged r = true
  member : w ∈ t
  serves : serves r la acc w = true

theorem held_sound {t} (h : held t r la acc = some w) : Held t r la acc w := by
  unfold held at h
  split at h
  next on =>
    have := List.find?_some h
    exact ⟨on, List.mem_of_find?_eq_some h, (Bool.and_eq_true_iff.1 this).2⟩
  next => cases h

theorem mem_lookup {t : Tlb} (on : paged r = true) (h : w ∈ Walk.root r.paging :: t)
    (covers : w.covers r.paging la = true) : w ∈ t.lookup r.paging la := by
  rw [Tlb.lookup, if_pos (Bool.and_eq_true_iff.1 on).1]
  exact List.mem_filter.2 ⟨h, covers⟩

theorem Held.quiet (h : Held v.tlb v.regs la acc w) :
    Quiet s i v (.translate la acc) (address cfg.isRam la w) := fun _ _ => by
  have ok := h.serves
  unfold Fast.serves at ok
  unfold address
  split at ok
  next page found =>
    simp only [Bool.and_eq_true] at ok
    have hit : v.tlb.Translate cfg.profile (cfg.cpu i) cfg.isRam v.regs.paging la acc none _ _ :=
      .hit w page (mem_lookup h.paged (.tail _ h.member) ok.1.2) found
        (by simp [Walk.keeps, List.isEmpty_iff.1 ok.1.1.1]) ok.2
        (Bool.or_eq_true_iff.2 (.inl ok.1.1.2))
    exact .alone (.answer rfl (.translate (.host hit (paged_host h.paged)))) rfl
  next => cases ok

/-- Follow the tables down from `w`. -/
@[specialize] def descend (cpu : CpuModel) (v : View cfg σ) (la : Bits 64) : Nat → Walk → Walk
  | 0, w => w
  | fuel + 1, w =>
    match w.result with
    | .table table =>
      let a := w.entryAddress table la
      let next := w.next cpu v.regs.paging la (seen v.ram (near v.queue a 8) a 8)
      if !w.level.is32 && table.writeBack && cfg.isRam table.base && w.covers v.regs.paging la &&
          !next.failed then
        descend cpu v la fuel next
      else w
    | _ => w

theorem descend_next (on : paged v.regs = true) (fuel) {extra : Tlb}
    (h : w ∈ Walk.root v.regs.paging :: extra) :
    descend (cfg.cpu i) v la fuel w = w ∨ Next s i { v with tlb := extra ++ v.tlb }
      { v with tlb := descend (cfg.cpu i) v la fuel w :: v.tlb } := by
  induction fuel generalizing w extra with
  | zero => exact .inl rfl
  | succ fuel ih =>
    unfold descend
    split
    case h_2 => exact .inl rfl
    rename_i table found
    extract_lets a next
    split
    case isFalse => exact .inl rfl
    rename_i ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    have member : w ∈ Walk.root v.regs.paging :: (extra ++ v.tlb) := List.mem_append_left v.tlb h
    have read : Next s i { v with tlb := extra ++ v.tlb } { v with tlb := [next] ++ v.tlb } := by
      refine .trans ?_ (.evict (v := v) [next] extra v.tlb)
      refine .access (.walk <| .host (.extend w table la _ (mem_lookup on member ok.1.2) found ok.2)
        (paged_host on)) rfl (.walkRead _ ?_)
      rw [Walk.entry, PageLevel.entryBytes, ok.1.1.1.1]
      exact (Contents.holds_place (by simp)).2 (seen_eq View.queue_eq rfl)
    refine .inr (read.trans ?_)
    rcases ih (extra := [next]) (.tail _ (.head _)) with e | h
    · rw [e]; exact .refl
    · exact h

/-- Walk from the root, keeping only the page found and `keep` older walks. -/
@[specialize] def View.fill (v : View cfg σ) (cpu : CpuModel) (keep : Nat) (la : Bits 64)
    (acc : Access) : View cfg σ :=
  let w := descend cpu v la 5 (.root v.regs.paging)
  if paged v.regs && serves v.regs la acc w then { v with tlb := w :: v.tlb.take keep }
  else { v with blocked := true }

theorem Next.fill {keep} : Next s i v (v.fill (cfg.cpu i) keep la acc) := by
  unfold View.fill
  dsimp only
  split
  next ok =>
    have ⟨on, ok⟩ := Bool.and_eq_true_iff.1 ok
    rcases descend_next (s := s) (i := i) (la := la) on 5 (extra := []) (.head _) with e | h
    · rw [e] at ok; cases ok
    · have := Next.evict (s := s) (i := i) (v := v)
        (descend (cfg.cpu i) v la 5 (.root v.regs.paging) :: v.tlb.take keep) (v.tlb.drop keep) []
      simp only [List.append_nil, List.cons_append, List.take_append_drop] at this
      exact h.trans this
  next => exact .refl

theorem succ_toNat (room : la.toNat % 4096 + 2 ≤ 4096) : (la + 1#64).toNat = la.toNat + 1 := by
  have := la.isLt
  simp only [Bits.toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem canonical_succ (room : la.toNat % 4096 + 2 ≤ 4096)
    (h : Segmentation.canonical r la = true) : Segmentation.canonical r (la + 1#64) = true := by
  have := la.isLt
  have next := succ_toNat room
  generalize la + 1#64 = lb at *
  cases five : r.cr4.la57 <;>
    simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
