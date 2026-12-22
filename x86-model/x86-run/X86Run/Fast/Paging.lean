






























          !next.failed then
        (Bool.or_eq_true_iff.2 (.inl ok.1.1.2))
        (by rw [succ_toNat two]; omega) (by omega)
        (by simp [Walk.keeps, List.isEmpty_iff.1 ok.1.1.1]) ok.2
        (descend (cfg.cpu i) v la 5 (.root v.regs.paging) :: v.tlb.take keep) (v.tlb.drop keep) []
        (paged_host on)) rfl (.walkRead _ ?_)
        descend cpu v la fuel next
      ((v.memory s i).view (.processor i)).get x = Ram.get v.ram x := by
      (x.addr < a || a + size ≤ x.addr || x.val == Ram.get v.ram x.addr || !x.missed)
      .hit w page (mem_lookup h.paged (.tail _ h.member) ok.1.2) found
      cases w.level <;> simp only [PageLevel.shift] <;> omega
      cases w.level <;> simp only [PageLevel.shift] <;> omega
      decide_eq_decide] at *
      else w
      exact (Contents.holds_place (by simp)).2 (seen_eq View.queue_eq rfl)
      exact h.trans this
      exact ih (by omega) h.2 (flatAt_succ two flat) same.2 (by rw [succ_toNat two]; omega)
      exact ih ⟨h.paged, h.member, serves_succ two ▸ h.serves⟩ (address_succ two (by omega) found)
      have two : la.toNat % 4096 + 2 ≤ 4096 := by omega
      have two : la.toNat % 4096 + 2 ≤ 4096 := by omega
      if !w.level.is32 && table.writeBack && cfg.isRam table.base && w.covers v.regs.paging la &&
      let a := w.entryAddress table la
      let next := w.next cpu v.regs.paging la (seen v.ram (near v.queue a 8) a 8)
      List.all_eq_true.2 fun x m => (each x m).1, List.map_congr_left fun x m => (each x m).2]
      Nat.shiftRight_eq_div_pow, Bits.toNat] at * <;> omega
      refine .access (.walk <| .host (.extend w table la _ (mem_lookup on member ok.1.2) found ok.2)
      refine .trans ?_ (.evict (v := v) [next] extra v.tlb)
      rw [List.length_cons] at *
      rw [Walk.entry, PageLevel.entryBytes, ok.1.1.1.1]
      Segmentation.lassViolation r (codeAccess r) la 1 := by
      simp only [List.append_nil, List.cons_append, List.take_append_drop] at this
      this, ← Nat.add_assoc, Config.isRam] at *
      w.permits r.paging acc
      { v with tlb := descend (cfg.cpu i) v la fuel w :: v.tlb } := by
    ((v.memory s i).stale (.processor i) x).all (!·.missed) = true ∧
    (acc : Access) : View cfg σ :=
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 x m)).1
    (covers : w.covers r.paging la = true) : w ∈ t.lookup r.paging la := by
    (flat : flatAt v.regs la = true) (same : holds v.ram a bytes = true)
    (found : address cfg.isRam la w = .ok a)
    (h : address cfg.isRam la w = .ok a) : address cfg.isRam (la + 1#64) w = .ok (a + 1) := by
    (h : Segmentation.canonical r la = true) : Segmentation.canonical r (la + 1#64) = true := by
    (h : w ∈ Walk.root v.regs.paging :: extra) :
    (h : ∀ x ∈ loc, ∃ a size, v.settled a size = true ∧ a ≤ x ∧ x < a + size) :
    (inside : first ≤ a ∧ a + bytes.length ≤ first + size) (h : Maps s i v la a bytes.length)
    (List.forall_mem_map.2 fun y m => ⟨_, _, clear, (held y m).1⟩)
    (room : la.toNat % 4096 + bytes.length ≤ 4096) :
    (room : la.toNat % 4096 + size ≤ 4096) (frame : a % 4096 + size ≤ 4096) :
    (·.elim (·.elim (Nat.not_lt.2 inside.1) (Nat.not_le.2 inside.2)) (bne_iff_ne.1 stale))
    beq_iff_eq]
    case h_2 => exact .inl rfl
    case isFalse => exact .inl rfl
    cases rest with
    cases size with
    decide_eq_true_eq] at *
    descend (cfg.cpu i) v la fuel w = w ∨ Next s i { v with tlb := extra ++ v.tlb }
    exact .alone (.answer rfl (.translate (.host hit (paged_host h.paged)))) rfl
    exact ⟨on, List.mem_of_find?_eq_some h, (Bool.and_eq_true_iff.1 this).2⟩
    extract_lets a next
    Fetches (Quiet s i v) (Stored v.ram first size) v.regs la bytes := by
    flatAt r (la + 1#64) = true := by
    have : (la.toNat + 1) % 2 ^ w.level.shift = la.toNat % 2 ^ w.level.shift + 1 := by
    have : (la.toNat + 1) / 2 ^ w.level.shift = la.toNat / 2 ^ w.level.shift := by
    have := List.find?_some h
    have := succ_toNat room
    have hit : v.tlb.Translate cfg.profile (cfg.cpu i) cfg.isRam v.regs.paging la acc none _ _ :=
    have member : w ∈ Walk.root v.regs.paging :: (extra ++ v.tlb) := List.mem_append_left v.tlb h
    have read : Next s i { v with tlb := extra ++ v.tlb } { v with tlb := [next] ++ v.tlb } := by
    have same : (a + 1) / pageBytes = a / pageBytes := by unfold pageBytes; omega
    have ⟨on, ok⟩ := Bool.and_eq_true_iff.1 ok
    List.isEmpty_iff.1 clear, Ram.get_eq]
    List.nil_append, List.filter_eq_self.2 (List.all_eq_true.1 keeps)]
    Maps s i v la a size := by
    match w.result with
    Nat → Prop
    next => cases h
    next ok => cases h; rw [same, if_pos ok]
    omega
    Quiet s i v (.fetch loc) (some (loc.map (Ram.get v.ram))) := fun _ _ => by
    Quiet s i v (.translate la (codeAccess v.regs)) (.ok a) ∧ Maps s i v (la + 1#64) (a + 1) size
    Quiet s i v (.translate la acc) (address cfg.isRam la w) := fun _ _ => by
    rcases descend_next (s := s) (i := i) (la := la) on 5 (extra := []) (.head _) with e | h
    rcases ih (extra := [next]) (.tail _ (.head _)) with e | h
    Reads (Quiet s i v) (Stored v.ram a size) := by
    refine .inr (read.trans ?_)
    refine ⟨flat, ⟨a, h.1, ⟨inside.1, show a < _ by omega⟩, same.1⟩, ?_⟩
    refine ⟨found ▸ h.quiet, ?_⟩
    rename_i ok
    rename_i table found
    rfl
    rw [Memory.fetched, List.any_eq_not_all_not, List.all_flatMap,
    serves r (la + 1#64) acc w = serves r la acc w := by
    simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
    simp [Segmentation.lassViolation, Segmentation.lastByte, Segmentation.wrongHalf, half]
    simp only [Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, Bits.toNat,
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [Bool.and_eq_true] at ok
    simp only [holds, Bool.and_eq_true, beq_iff_eq, List.length_cons] at *
    simp only [Walk.address, Walk.target, field_eq, succ_toNat room, Nat.pow_zero, Nat.div_one,
    simp only [Walk.covers, Walk.shift, found, Walk.tagOf, field_eq, succ_toNat room, this]
    split
    split
    split at h
    unfold descend
    v.copies.all (fun x => x.rewritten || x.missed) = true :=
    v.copies.all fun x => (x.rewritten || x.missed) &&
    w.dropped.isEmpty && (page.dirty || !acc.needsDirty) && w.covers r.paging la &&
    | .table table =>
    | _ => w
    | cons c rest =>
    | nil => trivial
    | succ =>
    | zero => trivial
    · exact h
    · have := Next.evict (s := s) (i := i) (v := v)
    · rw [e] at ok; cases ok
    · rw [e]; exact .refl
  (first ≤ y.1 ∧ y.1 < first + size) ∧ Ram.get ram y.1 = y.2
  (near v.queue a size).isEmpty &&
  cases five : r.cr4.la57 <;>
  dsimp only
  else { v with blocked := true }
  exact List.mem_filter.2 ⟨h, covers⟩
  exact quiet_fetch (settled_keeps clear)
  exact this.resolve_left
  exact ⟨⟨canonical_succ room h.1.1, h.1.2⟩, h.2.imp_right fun x => ⟨x.1, by omega⟩⟩
  generalize la + 1#64 = lb at *
  have : (v.memory s i).fetched (.processor i) loc = some (loc.map (Ram.get v.ram)) := by
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 fresh y m)).2
  have := la.isLt
  have := la.isLt
  have each x m := (h x m).elim fun _ h => h.elim fun _ h => settled_at (s := s) (i := i) h.1 h.2
  have half : Bits.msb (la + 1#64) = la.msb := by
  have next := succ_toNat room
  have ok := h.serves
  have same : Segmentation.lassViolation r (codeAccess r) (la + 1#64) 1 =
  have ⟨clear, fresh⟩ := Bool.and_eq_true_iff.1 h
  if paged r then t.find? fun w => w.tag == low >>> w.level.shift && serves r la acc w else none
  if paged v.regs && serves v.regs la acc w then { v with tlb := w :: v.tlb.take keep }
  induction bytes generalizing la a with
  induction fuel generalizing w extra with
  induction size generalizing la a with
  intro block held
  let low := la.toNat % 2 ^ r.cr4.linearBits
  let w := descend cpu v la 5 (.root v.regs.paging)
  List.all_eq_true.2 fun x m =>
  match w.result with
  match w.result with
  member : w ∈ t
  next => cases h
  next => cases h
  next => cases ok
  next => exact .refl
  next => rfl
  next found =>
  next ok =>
  next on =>
  next page _ =>
  next page found =>
  omega
  paged : paged r = true
  refine .access (.answer rfl .fetch) rfl (this ▸ Memory.Serve.fetch (m := v.memory s i) loc) ?_
  refine ⟨?_, rfl⟩
  rintro y ⟨m, rfl, stale⟩
  rw [Memory.stale, seenBy_near View.queue_eq (List.mem_range'_1.2 inside),
  rw [Tlb.lookup, if_pos (Bool.and_eq_true_iff.1 on).1]
  rw [← List.map_congr_left fun y m => (held y m).2, ← Function.comp_def, ← List.map_map]
  serves : serves r la acc w = true
  simp [Bits.field, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]
  simp only [Bits.toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Ram.get_eq] at this
  simp only [flatAt, succ_toNat room, same, Bool.or_eq_true, Bool.and_eq_true,
  simp only [View.memory, get_set_self, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
  simp only [View.memory, Memory.afterFetch, Memory.setPrefetched, set_set, get_set_self,
  split
  split
  split at h
  split at h
  split at ok
  unfold address
  unfold address at *
  unfold Fast.serves at ok
  unfold held at h
  unfold serves
  unfold View.fill
  | .page page =>
  | .page page => w.address page isRam la
  | 0 => True
  | 0, w => w
  | [] => true
  | _ => .unmodelled
  | _ => false
  | b :: rest => Ram.get ram a == b && holds ram (a + 1) rest
  | cons b rest ih =>
  | fuel + 1, w =>
  | nil => trivial
  | size + 1 =>
  | succ fuel ih =>
  | succ size ih =>
  | zero => exact .inl rfl
  | zero => trivial
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Translation through a held page, a whole walk at once, and a whole instruction at once. -/
/-- Code from `la` on is at `a`. -/
/-- Follow the tables down from `w`. -/
/-- No buffered store lies in the range, a fetch keeps every copy, and none fails it. -/
/-- The byte is in RAM, inside the range. -/
/-- The newest held page that serves the access. -/
/-- Walk from the root, keeping only the page found and `keep` older walks. -/
@[inline] def View.settled (v : View cfg σ) (a size : Nat) : Bool :=
@[specialize] def descend (cpu : CpuModel) (v : View cfg σ) (la : Bits 64) : Nat → Walk → Walk
@[specialize] def holds (ram : σ) (a : Nat) : List Byte → Bool
@[specialize] def View.fill (v : View cfg σ) (cpu : CpuModel) (keep : Nat) (la : Bits 64)
def address (isRam : PAddr → Bool) (la : Bits 64) (w : Walk) : Translation :=
def held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) : Option Walk :=
def Maps (s : X86Machine n) (i : Fin n) (v : View cfg σ) (la : Bits 64) (a : Nat) :
def paged (r : Regs) : Bool := r.cr0.pg && (r.efer.lma && !r.virt.inGuest)
def serves (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Bool :=
def Stored (ram : σ) (first size : Nat) (y : PAddr × Byte) : Prop :=
end X86.Fast
import X86Run.Fast.View
namespace X86.Fast
structure Held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Prop where
theorem address_succ (room : la.toNat % 4096 + 2 ≤ 4096) (frame : a % 4096 + 2 ≤ 4096)
theorem canonical_succ (room : la.toNat % 4096 + 2 ≤ 4096)
theorem descend_next (on : paged v.regs = true) (fuel) {extra : Tlb}
theorem fetches {bytes : List Byte} {first size}
theorem field_eq (x : Bits 64) (lo len) : x.field lo len = x.toNat / 2 ^ lo % 2 ^ len := by
theorem flatAt_succ (room : la.toNat % 4096 + 2 ≤ 4096) (h : flatAt r la = true) :
theorem Held.maps {size} (h : Held v.tlb v.regs la (codeAccess v.regs) w)
theorem Held.quiet (h : Held v.tlb v.regs la acc w) :
theorem held_sound {t} (h : held t r la acc = some w) : Held t r la acc w := by
theorem mem_lookup {t : Tlb} (on : paged r = true) (h : w ∈ Walk.root r.paging :: t)
theorem Next.fill {keep} : Next s i v (v.fill (cfg.cpu i) keep la acc) := by
theorem paged_host (on : paged r = true) : r.virt.inGuest = false := by simp_all [paged]
theorem quiet_fetch {loc : Loc} (keeps : v.copies.all (fun x => x.rewritten || x.missed) = true)
theorem reads {size} (clear : v.settled a size = true) :
theorem serves_succ (room : la.toNat % 4096 + 2 ≤ 4096) :
theorem settled_at {size x} (h : v.settled a size = true) (inside : a ≤ x ∧ x < a + size) :
theorem settled_keeps {size} (h : v.settled a size = true) :
theorem succ_toNat (room : la.toNat % 4096 + 2 ≤ 4096) : (la + 1#64).toNat = la.toNat + 1 := by
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {r : Regs} {la : Bits 64} {acc : Access} {w : Walk} {a : Nat}
