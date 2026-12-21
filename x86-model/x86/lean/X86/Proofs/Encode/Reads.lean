
































































      (fields_merge l fun s m e => (apart_at ok s m).resolve_right (by simp only [e]; nofun)).2
      (fields_merge l' fun s m e => (apart_at ok s m).resolve_left (by simp only [e]; nofun)).1
      (fun _ => id) (.inr (widens_low k).2) fun e => ⟨e, rfl⟩)
      (fun _ => List.mem_append_left _) (a.imp (·.1) (·.2)) ?_,
      (fun _ => List.mem_append_right _) (a.symm.imp (·.1) (·.2)) ?_⟩ <;>
      originOf (f.head d).x4 A = origin ∧ A.base = baseOf origin ∧ A.disp = disp ∧
      Parses d { f.head d with modrm := some m } f.variant.tuple size rest A
      ⟨false, base, some (index % 16), scale, disp⟩
    (a : align T = 1 ∨ align U = align T)
    (A : ModrmAddress) : Prop :=
    (car.less (fun _ n => widens_more k (by rintro rfl; simp at n) (by rintro rfl; simp at n)) rfl
    (congrArg (Option.map _) e).trans e.symm]
    (f.head d).opcode.zext 3 ++ m = x
    (fun e => ready (widens_more k nofun nofun e)) i
    (h.modrm <| k _ (by decide) ·), (h.size <| k _ (by decide) ·),
    (h.noLength <| k _ (by decide) ·), (h.vsib <| k _ (by decide) ·), (h.long <| k _ (by decide) ·),
    (if p.phase = .address then [] else c.rest) ++ p.imm
    (k : !T.contains .rounding && !T.contains .size && !T.contains .length) : Twin T m o := by
    (k : ∀ f (c : Ctx f) p a q, f.grants c.d n → Reads c x p a q → Reads c m p a q) :
    (l : Only T o) (l' : Only U o') (ok : apart T U) :
    (ok : apart T U) : Carries c T o ∧ Carries c U o' := by
    (ok : apart T U) : Puts (seq T U) (m >>= k) b o := blank_merge (a := o) ▸ h.bind r ok
    (ok : apart T U) : Twin (seq T U) (m >>= k) (o.merge o') :=
    (s : o.seg.isSome → o'.seg.isSome ∧ o'.rm.bind (·.base) = o.rm.bind (·.base)) : Carries c T o :=
    (size ≠ .b16 → sib → m.field 0 3 = 4) ∧ ∃ A, found = some A ∧
    (y : Reads c (k a) q b r) :
    a.elim (· ▸ Nat.mod_one _) (· ▸ h.low), (h.rep <| k _ (by decide) ·),
    Bool.eq_false_iff.2 fun k => nomatch e.symm.trans (formed_at l.formed k)
    byteIf, e, run_parse, Parser.feed_byte, changeHead, run_change, Pos.uses] <;> rfl
    Carries c T o → (T.contains .immFirst → Ready f p) → p.imm = o.imm ++ rest →
    congr 1
    Finds (seq T U) (m >>= k) Q (o.merge o') := by
    Finds T (do return g (← m)) P o := fun f c p r x y z =>
    Finds T m P ((needing n).merge o) := by
    found = some ⟨false, base, some (index % 16), scale, disp⟩ ∧
    fun e => (h.seg (s e).1).trans (s e).2⟩
    fun e => And.intro (l'.clear (·.seg) none rfl e) (b' e)
    funext x; simp [Pos.uses, Pos.use, bne, Bool.and_assoc]; rfl
    h.less (fun _ n => seq_right (by rintro rfl; simp at n))
    h.needs x (n x m),
    have : x ≠ g := fun h => e (h ▸ hx)
    if p.phase = .address then c.found else none, c.h.setFields.filter (!p.uses ·)⟩
    let size := f.operands.addressSize.getD d.mode.codeSize
    m.field 0 3 = f.rm.register.number % 8 ∧ rest = [] ∧ found = none
    o.rm.bind (·.base) = none := by
    Parses d { f.head d with modrm := some m } f.variant.tuple .b32 rest
    Puts (seq T U) (m >>= k) b (o.merge o') :=
    rcases s with s | s <;> rcases r with r | r <;> simp_all [Operands.merge]
    Reads c (do return g (← m)) p (g a) q := x.bind pure
    Reads c (if b then x else y) p a q := by simp [e, h]
    Reads c (if b then x else y) p a q := by simp [e, h]
    Reads c (m >>= k) p b r := by simp only [Reads] at *; simp [run_bind, x, y]
    Reads c m p a (q.use g) := by
    refine List.filter_congr fun x hx => ?_
    relax_merge ▸ h.finds.bind (fun a _ => (r a).finds) h.only (r a).only ok⟩
    simp [Pos.uses, this]
    simp only [Ctx.state, Ctx.stateWith, Pos.use]
    some ((c.m, c.stateWith t p.sawModrm), c.bytes p.sawModrm) := by
    T.contains s → U.contains s) (e : fields T o' = fields T o) (n : ∀ n ∈ o.needs, n ∈ o'.needs)
    { car with needs := fun n m => car.needs n (.tail _ m) } ready i
    ∃ a q, P a ∧ Reads c m p a q ∧ Passes T o p q rest
  (v.encoding == .legacy || map == 4) && prefixIn v.conditions != .p66 && !v.conditions.any setsW
  byteIf (p.phase == .start && !f.rm.bare) c.m ++
  cases e : f.variant.conditions.findSome? rmBits; · rfl
  cases f.operands.rm; rotate_left; · rfl
  cases g <;> cases r : o.rm <;> simp_all [setBy, Operands.merge] <;> grind
  cases o.length <;> rfl
  cases ph <;> simp [modrm, Ctx.stateWith, Ctx.bytes, Pos.sawModrm, run_bind, run_head, run_pure,
  cases x <;> cases e <;> rfl
  cases x <;> first | cases e; done | cases this
  d : Dialect
  deriving DecidableEq
  digit : m.field 3 3 = f.reg.number % 8
  exact ⟨a, q, pa, k f c p a q (car.needs n (.head _)) ra, i, u, ph⟩
  finds : Finds T m (fun _ => True) (relax o)
  finds : Finds T m (· = a) o
  found : Option ModrmAddress
  fun f c p r x y z => let ⟨a, q, e, s⟩ := h f c p r x y z; ⟨a, q, k a e, s⟩
  grind
  grind
  have : (fun a => a != g && !p.uses a) = fun a => !(p.use g).uses a := by
  have : c.state (q.use g) = c.state q := by
  have : T.contains .memory = false :=
  have := k.1.1.2.1
  have := l.3
  have := n x m
  have := n.1.1.1.1.1.1.2
  have a := align_seq l.formed l'.formed ok
  have b := no_base l (granted l fun n m => h.needs n (List.mem_append_left _ m))
  have b' := no_base l' (granted l' fun n m => h.needs n (List.mem_append_right _ m))
  have e := h.only.clear (·.length) none rfl k.2
  have r := l.one_rm l' ok
  have s := (apart_at ok .seg).imp (fun e => And.intro (l.clear (·.seg) none rfl e) (b e))
  imm : List Byte
  imm : q.imm = rest
  intro f c p rest car ready i
  intro f c p rest car ready i
  intro f c p rest car ready i
  let ⟨a, q, e, k, s⟩ := h f c p r x y z; ⟨g a, q, e, k.map, s⟩
  long : T.contains .long → longOnly f.variant
  low : f.opcode % align T = 0
  m : Byte
  mem : ∀ origin disp sib, f.rm = .mem origin disp sib →
  modrm : T.contains .modrm → f.rm.bare = false
  modrm_any e
  needs : ∀ n ∈ o.needs, f.grants c.d n
  noLength : T.contains .noLength → f.lengthBits = 0#2
  notMem : f.rm.isMemory = false → m.field 6 2 = 3 ∧
  notReg : f.rm.isMemory → m.field 6 2 ≠ 3
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p _ x (by grind) (i.trans (List.append_assoc ..))
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p rest
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p rest
  obtain ⟨b, r, qb, rb, j, v, ph'⟩ := r a pa f c q rest y (by grind) i
  obtain ⟨ph, u, i⟩ := p
  obtain ⟨x, -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨x, m, e⟩ := List.any_eq_true.1 e
  obtain ⟨x, y⟩ := car.split l l' ok
  only : Only T (relax o)
  only : Only T o
  p.used.contains g || p.phase == .address && g == .x4
  phase : (p.phase == .address || T.contains .operand) → q.phase = .address
  phase : Phase
  rcases e with e | e
  rcases o.rm with _ | _ | _ | _ | _ <;> first | exact fun _ => rfl | nofun
  recorded : f.rm.bare = false → ∀ x, f.operands.recorded = some x →
  refine (Bool.or_eq_true_iff.1 l.marked).resolve_left fun e => ?_
  refine .other (a := a) ?_
  refine ⟨a, q, pa, ra, i, u, fun e => ph ?_⟩
  refine ⟨b, r, qb, ra.bind rb, j, fun g e => v g ?_, ?_⟩
  refine ⟨h.less (fun _ n => seq_left (by rintro rfl; simp at n))
  refine ⟨l.1, congrArg (fun x => { x with needs := n :: o.needs }) l.2, ?_⟩
  rep : T.contains .rep → f.variant.encoding = .legacy
  rest : List Byte
  revert this
  run m (c.state p) (c.bytes p) = some ((a, c.state q), c.bytes q)
  rw [first_seq] at ready
  rw [needing_merge]
  rw [needing_merge]
  rw [Reads, this]; exact x
  rw [this]; rfl
  rwa [relax, ← h.only.clear (·.rounding) none rfl k.1.1, ← h.only.clear (·.size) none rfl k.1.2,
  same : fields T f.operands = fields T o
  seg : o.seg.isSome → f.rm.base = o.rm.bind (·.base)
  simp [Operands.merge, needing, blank]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
  simp only [Encode.marked, List.any_cons, List.all_cons, k] at *
  simp only [marked, this, Bool.and_eq_true] at n
  simp only [Reads, DecodeM.consume, run_change, Ctx.state, Ctx.stateWith, List.filter_filter]
  simp only [Ready, Bool.or_eq_true, beq_iff_eq] at e
  simp only [relax, Operands.merge]
  simp only [widens, Bool.and_eq_true, List.all_cons] at k
  size : T.contains .size → plainSize (mapOf f.opcodeKey) f.variant
  unfold Form.rm
  used : List PrefixField
  uses : ∀ g, (p.uses g || setBy o g) → q.uses g
  valid : f.valid d
  vsib : T.contains .vsib → f.operands.vvvv = none ∨ f.variant.encoding ≠ .evex
  vsib : ∀ base index scale disp, f.rm = .vsib base index scale disp → m.field 0 3 = 4 ∧
  { o with rounding := none, size := none, length := o.length.map fun _ => .v128 }
  { p with phase := if p.phase = .address then .address else .modrm }
  | .aaa => o.mask.isSome
  | .evexB => o.broadcast || o.rounding.isSome
  | .lock => o.lock
  | .nd => o.nd
  | .v4 => o.vvvv.isSome || o.rm.any (·.vectorIndex.isSome)
  | .vvvv => o.vvvv.isSome
  | .x4 => false
  | .z => o.zeroing
  · have := u g; have := @setBy_merge o o' g; grind
  · rw [in_seq (s := .operand) nofun]; grind
  · simp [Ctx.bytes, e, byteIf, c.notMem (by simp_all [RmField.bare])]
  · simp [Ctx.bytes, e, byteIf]
  ∀ f (c : Ctx f) p rest,
  ∀ o u bs, run (addressParser size) ⟨d, h, t, o, u⟩ (rest ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)
  ⟨(fields_less (fun s m => k s (by revert s; decide)) h.same).trans e, fun x m =>
  ⟨.impossible k, fun _ _ _ _ car => nomatch car.needs _ (.head _)⟩
  ⟨a, p, e, .pure, i, fun g e => by cases g <;> simpa [setBy, blank] using e, by simp⟩
  ⟨c.d, { c.h with modrm := if p.phase = .start then none else some c.m }, t,
  ⟨h.only, .map (h.finds.mono fun _ => congrArg g)⟩
  ⟨h.only, .map h.finds⟩
  ⟨h.only, h.finds.mono fun _ _ => trivial⟩
  ⟨h.only.both r.only ok, h.finds.bind (fun _ e => e ▸ r.finds) h.only r.only ok⟩
  ⟨h.only.need k, h.finds.need fun _ _ _ _ _ _ => id⟩
  ⟨h.only.widen k nofun, h.finds.widen k⟩
  ⟨relax_merge ▸ h.only.both (r a).only ok,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What each reader finds in the bytes of a form. -/
/-- `m` acts as `x` if the need is granted. -/
/-- A field that is clear counts as used. -/
/-- A part that no reader reads. -/
/-- A reader for which nothing is written. -/
/-- A reader that ends the line. -/
/-- A valid form, with its ModRM byte and what follows. -/
/-- In a form that holds `o`, the reader finds a value of which `P` holds. -/
/-- Only the size decides 66 and W. -/
/-- The constant comes next. -/
/-- The form holds `o` in the fields of `T`, and suits the marks. -/
/-- What a processor sees that ignores rounding control or byte 66. -/
@[expose] public section
abbrev Ctx.h (c : Ctx f) : Head := f.head c.d
abbrev Ctx.state (c : Ctx f) : Pos → DecodeState := c.stateWith f.variant.tuple
abbrev Ready (f : Form) (p : Pos) : Prop := (p.phase == .address || f.rm.bare) = true
def Ctx.bytes (c : Ctx f) (p : Pos) : List Byte :=
def Ctx.stateWith (c : Ctx f) (t : TupleType) (p : Pos) : DecodeState :=
def Finds (T : Slots) (m : DecodeM α) (P : α → Prop) (o : Operands) : Prop :=
def longOnly (v : Variant) : Bool := v.conditions.contains .only64 && !v.conditions.any setsW
def Parses (d : Dialect) (h : Head) (t : TupleType) (size : Size16Up) (rest : List Byte)
def plainSize (map : Nat) (v : Variant) : Bool :=
def Pos.sawModrm (p : Pos) : Pos :=
def Pos.sawRm (p : Pos) : Pos := { p with phase := .address }
def Pos.use (p : Pos) (g : PrefixField) : Pos := { p with used := g :: p.used }
def Pos.uses (p : Pos) (g : PrefixField) : Bool :=
def Reads (c : Ctx f) (m : DecodeM α) (p : Pos) (a : α) (q : Pos) : Prop :=
def relax (o : Operands) : Operands :=
def setBy (o : Operands) : PrefixField → Bool
end Puts
end Reads
end X86.Encode
inductive Phase | start | modrm | address
module
namespace Puts
namespace Reads
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.Select
public import X86.Proofs.Encode.Slots
structure Carries (c : Ctx f) (T : Slots) (o : Operands) : Prop where
structure Ctx (f : Form) where
structure Passes (T : Slots) (o : Operands) (p q : Pos) (rest : List Byte) : Prop where
structure Pos where
structure Puts (T : Slots) (m : DecodeM α) (a : α) (o : Operands) : Prop where
structure Twin (T : Slots) (m : DecodeM α) (o : Operands) : Prop where
theorem bind {k : α → DecodeM β} {b} (h : Puts T m a o) (r : Puts U (k a) b o') (ok : apart T U) :
theorem bind {m : DecodeM α} {k : α → DecodeM β} {a b} (x : Reads c m p a q)
theorem Carries.less (h : Carries c U o') (k : ∀ s, s ∉ [.immFirst, .notReg, .vexOnly] →
theorem Carries.split (h : Carries c (seq T U) (o.merge o')) (l : Only T o) (l' : Only U o')
theorem consume {g} : Reads c (DecodeM.consume g) p () (p.use g) := by
theorem dialect : Reads c DecodeM.dialect p c.d p := run_dialect
theorem Finds.bind {k : α → DecodeM β} {P Q} (h : Finds T m P o) (r : ∀ a, P a → Finds U (k a) Q o')
theorem Finds.map {g : α → β} {P} (h : Finds T m (fun a => P (g a)) o) :
theorem Finds.mono {P Q : α → Prop} (h : Finds T m P o) (k : ∀ a, P a → Q a) : Finds T m Q o :=
theorem Finds.need {n P} (h : Finds T x P o)
theorem Finds.pure {P} (e : P a) : Finds [] (Pure.pure a) P blank := fun _ _ p _ _ _ i =>
theorem Finds.widen {e P} (h : Finds T m P o) (k : widens e T U) : Finds U m P o := by
theorem form_base : f.rm.base = f.operands.rm.bind (·.base) := by
theorem granted (l : Only T o) (n : ∀ n ∈ o.needs, f.grants c.d n) : marked T o := by
theorem head : Reads c DecodeM.head p (c.state p).head p := run_head
theorem impossible (k : wellFormed T) : Puts T m a impossible :=
theorem last (h : Puts T m a o) : Puts T m a (o.merge blank) := merge_blank.symm ▸ h
theorem long : Reads c in64BitMode p c.d.is64Bit p := run_long
theorem map {g : α → β} (h : Puts T m a o) : Puts T (do return g (← m)) (g a) o :=
theorem map {m : DecodeM α} {g : α → β} {a} (x : Reads c m p a q) :
theorem modrm (e : f.rm.bare = false) : Reads c DecodeM.modrm p c.m p.sawModrm :=
theorem modrm_any {t} (e : f.rm.bare = false) : run modrm (c.stateWith t p) (c.bytes p) =
theorem need {n} (h : Puts T m a o) (k : Need.steady T n) : Puts T m a ((needing n).merge o) :=
theorem needing_merge {n} : (needing n).merge o = { o with needs := n :: o.needs } := by
theorem no {b : Bool} {x y : DecodeM α} {a} (e : b = false) (h : Reads c y p a q) :
theorem no_base (l : Only T o) (n : marked T o) (e : T.contains .seg = false) :
theorem Only.need {n} (l : Only T o) (k : Need.steady T n) : Only T ((needing n).merge o) := by
theorem pure {a : α} : Reads c (Pure.pure a) p a p := run_pure a
theorem pure {b} (e : a = b) : Puts [] (Pure.pure a) b blank := ⟨.blank, .pure e⟩
theorem ready (e : Ready f p) : c.bytes p = p.imm := by
theorem relax_merge : relax (o.merge o') = (relax o).merge (relax o') := by
theorem require {b} (e : b = true) : Reads c (DecodeM.require b) p () p := e ▸ pure
theorem setBy_merge {g} (e : setBy (o.merge o') g) : setBy o g || setBy o' g := by
theorem skip {k : α → DecodeM β} {b} (h : Puts T m a blank) (r : Puts U (k a) b o)
theorem skip {m : DecodeM α} {a g} (x : Reads c m p a q) (e : g ∉ c.h.setFields) :
theorem state : Reads c DecodeM.state p (c.state p) p := run_state
theorem to {b} (h : Puts T m a o) (e : a = b) : Puts T m b o := e ▸ h
theorem to {m : DecodeM α} {a b} (x : Reads c m p a q) (e : a = b) : Reads c m p b q := e ▸ x
theorem Twin.bind {k : α → DecodeM β} (h : Twin T m o) (r : ∀ a, Twin U (k a) o') (a : α)
theorem Twin.last (h : Twin T m o) : Twin T m (o.merge blank) := merge_blank.symm ▸ h
theorem Twin.map {g : α → β} (h : Twin T m o) : Twin T (do return g (← m)) o :=
theorem Twin.other (h : Puts T m a (relax o)) : Twin T m o :=
theorem Twin.pure : Twin [] (Pure.pure a) blank := ⟨.blank, .pure trivial⟩
theorem Twin.same (h : Puts T m a o)
theorem widen (h : Puts T m a o) (k : widens none T U) : Puts U m a o :=
theorem yes {b : Bool} {x y : DecodeM α} {a} (e : b = true) (h : Reads c x p a q) :
variable {f : Form} {c : Ctx f} {p q r : Pos}
variable {T U : Slots} {m x y z : DecodeM α} {a : α} {o o' : Operands}
variable {α β : Type} {sz : Size}
