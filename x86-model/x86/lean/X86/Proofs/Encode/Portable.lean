










































        bne_iff_ne.1 (List.all_eq_true.1 k.1 x m))) (q x m)⟩,
        k.2.imp fun _ k => List.all_eq_true.1 k x m)) (l x m) (r x m)⟩,
        sz = .b16 ∧ half = .b16) := by
      ((Bool.not_eq_true' _).mp t)⟩⟩ (l.lasts e k) (valid_of_bytes e)) e⟩
      (wordForm [.amd] f.operands ∈ extend sz [regGpr dst, rm src] .signed half ∨
      CpuModel.hasQuirk, Quirk.vendor] using valid_of_bytes e
      fun x m => a.fits _ x (s x m)⟩, fun x m => a.fits _ x (t x m)⟩, u⟩, v⟩, w⟩
      fun x m => a.grants x (a.vendor.imp_right (.imp_right fun k =>
      leb_iff] <;> grind
      rcases own with rfl | rfl | rfl | rfl <;>
      simp [Encode.extend, extendDouble, movsxd, op, onlyIf, wordForm] at n ⊢
      using valid_of_bytes e
      · exact Nat.zero_le _
      · rw [more .avx10v2 ‹_›, more .avx10 ‹_›]; exact Nat.le_max_right _ _
    (e : (wordForm [.intel] o).bytes 0 (vary base .intel false) = some bs) : Everywhere base i :=
    (e : f.bytes 0 (vary base .intel false) = some bs) : Everywhere base i :=
    (e : f.bytes n c = some bs) : f.bytes n d = some bs := by
    (extendRax sz dst half src).all (·.variant.conditions.all (· != .intel)) := by
    (is : i = .move (.extend .signed sz dst half src)) : Everywhere base i := by
    (k : !E.contains .fails && !E.contains .noTrack) (n : f.variant.conditions.all (· != .intel))
    (k : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ ∃ E, n.steady E) :
    (l : f.operands.needs.all Need.lasts) (e : f.bytes 0 (vary base .intel false) = some bs) :
    (l : Only E o) (k : !E.contains .fails && !E.contains .noTrack)
    (mode : d.mode.codeSize = b.mode.codeSize) (e : f.bytes n b = some bs) :
    (n : f.variant.conditions.all (· != .intel)) (e : f.bytes 0 (vary base .intel false) = some bs)
    (v : (variations base).all (f.valid ·) = true) (e : f.bytes n base = some bs) :
    (v : f.valid c = true) {b : Dialect}
    (v s) : f.operands.needs.all Need.lasts ∧ f.bytes 0 (vary base v s) = some bs :=
    .inr ⟨rfl, n, E, l.steady e⟩, .inr ⟨rfl, l.clear (s := .noTrack) (·.noTrack) false rfl
    bs ∈ (forms i).filterMap (Form.bytes n d) :=
    bs ∈ encodings d i := by
    bs ∈ portableEncodings base i :=
    by cases d.cpu.vendor <;> cases d.allSegments <;> simp [variations],
    cases n : f.operands.noTrack <;> simp only [Form.head, mode, n] <;> rfl
    cases sz <;> cases half <;> simp [Encode.extend, extendDouble, movsxd, op, onlyIf] at own <;>
    cases x <;> first | cases k; done | cases this
    cases x <;> simp_all [Need.steady, Need.lasts]
    d.Extends (baseline d.mode features) :=
    Everywhere base i := by
    Everywhere base i := by
    exact lastingNeeds (a g) m (valid_of_bytes e) (a g).more.codeSize e
    f.meets c x = true → f.meets d x = true := by
    f.operands.needs.all (Need.steady E) := by
    f.operands.needs.all Need.lasts :=
    f.valid c = true → f.valid d = true := by
    first
    fun _ => ⟨⟨x.1, x.2, x.3, x.4, x.5⟩, .inl rfl, .inl rfl⟩⟩
    fun x m => List.all_eq_true.1 e x (List.contains_iff_mem.1 m)
    have : f.grants c x := by simp_all [Form.valid]
    have := List.all_eq_true.1 (l.steady e) x m
    n.lasts = true → f.grants c n = true → f.grants d n = true := by
    nomatch n.symm.trans (List.all_eq_true.1 neutral_extendRax f x)
    obtain ⟨x, m, k⟩ := List.any_eq_true.1 k
    simp only [Form.meets, a.head, a.long, CpuModel.hasQuirk, Quirk.vendor, Bool.or_eq_true,
    simp only [Form.operandBytes, long_eq mode, mode]; rfl
    simpa [Form.valid, join, Operands.merge, needing, Form.grants, Form.meets, CpuModel.has,
    split
    unfold CpuModel.avx10Version
    { vary base .intel false with cpu.features := fun x => x == .hypervisor || base.cpu.has x }
    { vary base .intel false with cpu.features := fun x => x == .svmLock || base.cpu.has x }
    | .amd, s => ⟨_, n, spread (f := wordForm [] o) l k rfl e .amd s⟩⟩
    | .intel, s => ⟨_, m, spread (f := wordForm [] o) l k rfl e .intel s⟩
    | exact .of m' l k rfl e
    | simp [Form.valid, Form.meets, CpuModel.hasQuirk, Quirk.vendor] at v
    · exact Nat.zero_le _, nofun⟩
    · split
    ∃ f ∈ lastingForms i, (portableBytes base i 0 f).isSome := fun ⟨bs, h⟩ => by
    ⟨e, List.all_eq_true.2 fun c k => Bool.or_eq_true_iff.2 (.inl (List.all_eq_true.1 v c k))⟩⟩⟩
    ⟨e, List.all_eq_true.2 fun c k => Bool.or_eq_true_iff.2 (.inr ?_)⟩⟩⟩
    ⟨f, (List.mem_filter.1 m).1, bytes_of_valid mode (a.valid (List.mem_filter.1 m).2 v) e⟩
    ⟨rfl, id, fun _ e => Bool.or_eq_true_iff.2 (.inr e), Nat.le_refl _, id⟩
    ⟨rfl, id, fun _ e => Bool.or_eq_true_iff.2 (.inr e), Nat.le_refl _, id⟩
    ⟨⟨⟨⟨⟨⟨⟨a.headValid _ p, fun x m => a.meets x (a.vendor.imp_right (.imp_right fun k =>
  cases h.encoding <;> grind
  cases n : f.variant.conditions.all (· != .intel); rotate_left; · exact .of m l k n e
  cases n <;> simp only [Form.grants, Need.lasts, Need.steady, a.head] at * <;> grind
  cases r <;> simp only [RegField.fits] <;> grind
  cases x <;>
  exact bytes_of_valid extends_vary.codeSize (m ▸ k ▸ valid_of_bytes x) e
  exact e
  exact fun ⟨⟨⟨⟨⟨⟨⟨p, q⟩, r⟩, s⟩, t⟩, u⟩, v⟩, w⟩ =>
  exact List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨g, List.mem_filter.2 ⟨m, l⟩, e⟩)
  f.variant.conditions.all (· != .intel) ∧ ∃ E, f.operands.needs.all (Need.steady E)
  grind
  grind
  have : Encode.marked E f.operands := (Bool.or_eq_true_iff.1 l.marked).resolve_left fun k => by
  have : stable .intel = false := rfl
  have := a.apx
  have := a.apx
  have := a.apx
  have := a.meets
  have := a.more.apx
  have := a.more.avx10
  have := a.more.features
  have := a.more.features .apx
  have := a.more.features .avx512f
  have := a.more.vex
  have := a.segments
  have := valid_of_bytes e
  have head : headBytes (f.head d) = headBytes (f.head c) := by
  have m' := m
  have more : ∀ x, (baseline d.mode features).cpu.has x = true → d.cpu.has x = true :=
  have own := (List.mem_append.1 m).resolve_left fun x =>
  have same : f = wordForm [.intel] (join [opSize sz, regGpr dst, rm src]) ∧
  have same : f.operandBytes n d = f.operandBytes n c := by
  have v := valid_of_bytes e
  have wide (w b) : wAllows d w b = wAllows c w b := by cases b <;> simp only [wAllows, a.long]
  have ⟨k, t⟩ := Bool.and_eq_true_iff.1 k
  List.all_eq_true.2 fun x m => by
  List.mem_filterMap.2
  List.mem_flatMap.2 ⟨n, width, List.mem_filterMap.2 ⟨f, m, Option.filter_eq_some_iff.2
  more : d.Extends c
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, k, _, x⟩ := h (vary base v s) extends_vary
  obtain ⟨c, k, a⟩ := above_variation x
  obtain ⟨e, all⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨E, l, k⟩ := good.slots f m
  obtain ⟨E, l, k⟩ := good.slots f m
  obtain ⟨E, l, k⟩ := good.slots g m
  obtain ⟨f, m, _, e⟩ := h
  obtain ⟨f, m, _, e⟩ := h
  obtain ⟨f, m, bs, e⟩ := h (vary base .intel false) extends_vary
  obtain ⟨f, m, bs, e⟩ := h (vary base .intel false) extends_vary
  obtain ⟨f, m, e⟩ := List.mem_filterMap.1 m
  obtain ⟨f, m, l, e⟩ := h base.cpu.vendor base.allSegments
  obtain ⟨g, m, bs, e⟩ := h (vary base .amd false) extends_vary
  obtain ⟨g, m, l, e⟩ := h v s
  obtain ⟨n, width, m⟩ := List.mem_flatMap.1 m
  obtain ⟨rfl, twin | ⟨rfl, rfl⟩⟩ := same
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 k
  obtain ⟨v, -, k⟩ := List.mem_flatMap.1 k
  rcases a.segments with e | ⟨-, e⟩ <;> simp only [Form.head, a.more.codeSize, e, a.long] <;> rfl
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 all c k) with v | o
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  rcases src with ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ <;> rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;>
  refine List.mem_flatMap.2 ⟨n, width, ?_⟩
  refine ⟨bs, fun v s => ⟨f, m, l, ?_⟩⟩
  refine ⟨f, List.mem_filter.2 ⟨m, l⟩, Option.isSome_iff_exists.2 ⟨bs, Option.filter_eq_some_iff.2
  revert e; cases d.mode <;> cases c.mode <;> decide
  rw [Form.bytes, v, head, same]
  rw [Form.bytes, valid_of_bytes e] at e
  rw [one, List.mem_singleton] at m k
  segments : d.allSegments = c.allSegments ∨ c.allSegments = false ∧ f.operands.noTrack = false
  simp only [Dialect.apx, a.long]
  simp only [Encode.headValid, escapeValid, a.long]
  simp only [Form.valid, a.head, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at l ⊢
  simp_all [Encode.marked]
  split <;> first | rfl | split <;> rfl
  split at k
  subst is
  unfold Dialect.is64Bit
  unfold Encode.portable at k
  unfold extendRax onlyIf
  vendor : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ f.Neutral
  { base with cpu.vendor := v, allSegments := s }
  · exact .of (.head _) .blank rfl rfl e
  · exact .of m l (Bool.and_eq_true_iff.1 k).1 (Bool.and_eq_true_iff.1 k).2 e
  · exact .twins m (List.mem_append_right _ twin) l k e
  · exact h.extend good rfl
  · exact h.single rfl m (l.lasts e k) e
  · exact h.single rfl m (l.lasts e k) e
  · exact h.skinit
  · exact lastingNeeds (a f) m v x.codeSize e
  · exact nomatch h.tdcall
  · obtain ⟨g, m, e⟩ := List.mem_filterMap.1 (List.contains_iff_mem.1 o)
  · simpa [Form.valid, join, Operands.merge, needing, Form.grants, Form.meets, CpuModel.has]
  ∀ d : Dialect, d.Extends base → ∃ f ∈ forms i, ∃ bs, f.bytes 0 d = some bs
  ∃ bs, ∀ v s, ∃ f ∈ forms i, f.operands.needs.all Need.lasts ∧ f.bytes 0 (vary base v s) = some bs
  ⟨0x63, ⟨.legacy, cs ++ [.only64, .w .w0, .memory], .unscaled⟩, o⟩
  ⟨bs, fun
  ⟨bs, fun v s => ⟨f, m, spread l k n e v s⟩⟩
  ⟨l.lasts e k, bytes_of_valid extends_vary.codeSize (Above.valid ⟨extends_vary,
  ⟨rfl, id, fun _ => id, Nat.le_refl _, id⟩
  ⟨rfl, id, more, by
  ⟨vary base d.cpu.vendor d.allSegments,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! More features keep a form valid, and some form is valid in every variation. -/
/-! Portable bytes exist -/
/-- Each extension has a form. -/
/-- Intel with few segments allows the least. -/
/-- The form does not ask for Intel. -/
/-- The two vendors' forms of MOVSXD have the same bytes. -/
@[expose] public section
abbrev vary (base : Dialect) (v : Vendor) (s : Bool) : Dialect :=
def Everywhere (base : Dialect) (i : Instr) : Prop :=
def Form.Neutral (f : Form) : Prop :=
def Somewhere (base : Dialect) (i : Instr) : Prop :=
def wordForm (cs : List When) (o : Operands) : Form :=
end Above
end X86.Encode
include a
module
namespace Above
namespace X86.Encode
open Insn Decode
public import X86.Encode.Portable
public import X86.Proofs.Encode.Sound
structure Above (f : Form) (d c : Dialect) : Prop where
theorem above_variation {base} (x : d.Extends base) : ∃ c ∈ variations base, ∀ f, Above f d c :=
theorem apx : c.apx = true → d.apx = true := by
theorem bytes_of_valid (mode : d.mode.codeSize = c.mode.codeSize) (v : f.valid d = true) {n bs}
theorem encodings_of_portable {base i bs} (x : d.Extends base) (m : bs ∈ portableEncodings base i) :
theorem Everywhere.of (m : f ∈ forms i) (l : Only E f.operands)
theorem Everywhere.portable : Everywhere base i →
theorem Everywhere.twins {o} (m : wordForm [.intel] o ∈ forms i) (n : wordForm [.amd] o ∈ forms i)
theorem extends_baseline {features} (e : features.all d.cpu.has = true) :
theorem extends_vary {v s w t} : (vary base v s).Extends (vary base w t) :=
theorem fits (h : Head) (r : RegField) : r.fits c h = true → r.fits d h = true := by
theorem grants (n : Need)
theorem head : f.head d = f.head c := by
theorem headValid (h : Head) : headValid c h = true → headValid d h = true := by
theorem lastingNeeds {n i bs} (a : Above f d c) (m : f ∈ lastingForms i)
theorem long : d.is64Bit = c.is64Bit := long_eq a.more.codeSize
theorem long_eq (e : d.mode.codeSize = c.mode.codeSize) : d.is64Bit = c.is64Bit := by
theorem meets (x : When) (k : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ x ≠ .intel) :
theorem neutral_extendRax {sz dst half src} :
theorem Only.lasts (l : Only E f.operands) (e : f.bytes 0 c = some bs) (k : !E.contains .fails) :
theorem Only.steady (l : Only E f.operands) (e : f.bytes 0 c = some bs) :
theorem portable_of_valid {base i n bs} (width : n ∈ [0, 1, 2]) (m : f ∈ lastingForms i)
theorem Somewhere.everywhere (good : Good i (forms i)) (h : Somewhere base i) :
theorem Somewhere.extend {sz dst half src} (good : Good i (forms i)) (h : Somewhere base i)
theorem Somewhere.single (h : Somewhere base i) {g} (one : forms i = [g]) (m : f ∈ forms i)
theorem Somewhere.skinit (h : Somewhere base (.svm .skinit)) : Everywhere base (.svm .skinit) := by
theorem Somewhere.tdcall : ¬Somewhere base (.confidential .tdcall) := fun h => by
theorem spread (l : Only E f.operands) (k : !E.contains .fails && !E.contains .noTrack)
theorem valid (l : f.operands.needs.all Need.lasts = true) :
theorem valid_of_bytes {n bs} (e : f.bytes n c = some bs) : f.valid c = true := by
variable (a : Above f d c)
variable {base : Dialect} {i : Instr} {bs : List Byte} {E : Slots}
variable {c d : Dialect} {f : Form}
