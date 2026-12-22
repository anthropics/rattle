


























        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
      exact congrArg some (by unfold pageBytes PAddr; omega)
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
      leb_iff.2 (by unfold pageBytes; omega)
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      x.mem) :
    (.bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, k _⟩))))))))))))
    (.undefine fun _ => ?_))))))))
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes) (k : Q v r x) :
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q ((a.set .rsp (sp + 8#64)).set g v) x.mem) :
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    (k : Q (a.set .rsp sp) (s.space.store x.mem sp.toNat (a.gpr.get g).toBytes)) :
    (k : ∀ f, Q { (a.set .rax (.ofNat 64 (n / 10))).set .rdx (.ofNat 64 (n % 10)) with flags := f }
    (k : ∀ loc, loc = s.space.loc kind la.toNat bytes.length → loc.length = 8 →
    (rdx : a.gpr.get .rdx = 0#64) (rcx : a.gpr.get .rcx = 10#64)
    (restarts : s.Restarts x) (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
    (∀ f, Q { a.set g (value a.gpr) with flags := f } x.mem) → s.Computes i a x Q
    .ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + d) }) := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
    bne_eq_false_iff_eq.2 (BitVec.eq_of_toNat_eq (by simp [Sign.extend, Bits.zext]; omega))
    cases free
    fun t => t.get g * t.get src := by
    generalize Flags.ofBits _ = own
    if_pos (by rfl), Physical.locateLines, if_pos (leb_iff.2 (by unfold lineBytes; omega))]
    induction flags generalizing r with
    induction flags generalizing r with
    omega
    refine BitVec.eq_of_toNat_eq ?_
    refine ⟨trivial, fun free _ => ?_⟩
    rfl
    rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_append]
    rw [Contents.read, eight, here, held.seen same, ofBytes_toBytes]
    rw [show r.gpr.get .rdx = _ from rdx, show r.gpr.get .rax = _ from rax]
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    s.Computes (.arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)) a x Q := by
    s.Computes (.stack (.pop .b64 (.reg (.low g)))) a x Q := by
    s.Computes (.stack (.push .b64 (.reg (.low g)))) a x Q := by
    s.Runs (Sem.locate .ss la 8 kind) r x Q := by
    s.Runs (Sem.locate .ss sp 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
    s.Runs (Sem.locate .ss sp 8 .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
    s.Runs (Sem.undefine u (n := n) operands flags) r x Q := by
    Sem.stackOffset d env r = .ret (r.gpr.get .rsp + d, r) := by
    Sets (.arithmetic (.unary .neg .b64 (.inPlace (.reg (.low g))) .set)) g (-·.get g) := by
    simp
    simp [Bits.zext]
    simp [Physical.tears, Physical.tearing, List.range'_succ, whole]
    simp [size, AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
    space.Permits kind (space.loc kind la size) :=
    | cons _ _ ih => exact ih (r := { r with flags := _ }) k
    | cons _ _ ih => exact ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) k⟩
    | nil => exact k _
    | nil => exact k _
    · exact ⟨rfl, _, rfl, k _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
  all_goals
  case add | sub => exact ⟨rfl, _, rfl, k _⟩
  cases free
  cases op
  congr 1 <;> (ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)
  Contents.read_write_place (Table.const 0#8) (loc := List.range 8) rfl List.nodup_range v
  exact .bind (.done (moveStack o) ⟨rfl, _, rfl, k⟩)
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done (when_false ok)
  exact .done (moveStack o) ⟨rfl, _, rfl, k⟩
  exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩
  exact ⟨rfl, _, rfl, k _⟩
  exact ⟨rfl, _, rfl, k _⟩
  exact ⟨rfl, _, rfl, k _⟩
  exact ⟨rfl, _, rfl, k _⟩
  fun _ _ _ _ k => .movReg (k _)
  fun _ inside => (AddressSpace.mem_loc inside).elim fun _ found => ⟨_, found.2⟩
  have fits : Sign.overflows .unsigned 64 (.ofNat 129 n / 10#129) = false :=
  have ok := Bool.or_eq_false_iff.2 ⟨congrArg (·.toNat == 0) rcx, fits⟩
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  have quotient : Bits.zext 64 (.ofNat 129 n / 10#129) = .ofNat 64 (n / 10) :=
  have remainder : Bits.zext 64 (.ofNat 129 n % 10#129) = .ofNat 64 (n % 10) :=
  have span : Span la 8 := ⟨by omega, by omega⟩
  have ten : Bits.zext 129 (r.gpr.get .rcx) = 10#129 := congrArg _ rcx
  have value : v = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
  have wide : Bits.zext 129 (r.gpr.get .rdx ++ r.gpr.get .rax) = BitVec.ofNat 129 n := by
  have zip : loc.place v = loc.zip v.toBytes := by
  have ⟨a, (found : s.space.lookup kind la.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .bind (.bind (.done (stackOffset o) (.bind ?_)))
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  refine .bind (.done rfl (.bind (.bind (.done (stackOffset o) ?_))))
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
  refine .bind (.done rfl (.lift ?_))
  refine .bind (.done rfl (.lift ?_))
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind ⟨trivial, fun free _ => ?_⟩
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  refine .mono (.storeSlot plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  refine .slot o plain restarts held rfl aligned low fun loc here eight whole => ?_
  refine .slot o plain restarts held size aligned low fun loc here eight whole => ?_
  refine bind_done rfl (bind_done rfl ?_)
  refine bind_done rfl ?_
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  rfl
  rintro _ _ _ _ k r _ rfl
  rintro _ _ _ _ k r _ rfl
  rintro _ _ _ _ k r _ rfl
  rintro _ _ _ _ k r _ rfl
  rintro _ _ _ _ k r _ rfl
  rintro r _ rfl
  rintro r o rfl
  rintro r o rfl
  rw [AddressSpace.store, length_toBytes, ← size, ← here, ← zip] at k
  rw [BitVec.add_zero]
  rw [BitVec.setWidth_mul _ _ (by omega)]
  rw [Physical.load, Physical.split, whole]
  rw [Physical.locate, show min 8 (pageBytes - la.toNat % pageBytes) = 8 by unfold pageBytes; omega,
  rw [Physical.store, Physical.split, whole]
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  rw [← quotient, ← remainder, ← wide, ← ten] at k
  rw [← wide, ← ten] at fits
  rwa [value] at k
  simp [Bits.splice, Bits.zext, Bits.slice, ← BitVec.xor_assoc]
  simp [pure, Bits.zext, Bits.slice]
  simp only [Bits.slice, Sign.product, Sign.extend, Bits.sext, Bits.zext, BitVec.ushiftRight_zero]
  simp only [← low_product] at k
  subst rsp
  · have next j (within : j < 8) : s.space.lookup kind (la.toNat + j) =
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) 8 = true :=
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
  · show s.Runs (Sem.forM _ flags) r x Q
  ∀ (s : WpEnv) a x Q,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Registers -/
/-! ## The stack -/
/-! Rules for the instructions that `X86Demo.ProofInfra.Proofs.Insn` lacks. -/
/-- Eight aligned bytes are in one page, and are accessed at once. -/
/-- The instruction sets `g` to `value` of the registers, and may change the flags. -/
@[expose] public section
def Sets (i : Instr) (g : Gpr) (value : Table Gpr U64 → U64) : Prop :=
end X86.User.WpEnv
include plain restarts aligned low
module
namespace X86.User.WpEnv
open Insn
public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Insn
public import X86Demo.ProofInfra.Proofs.Linear
theorem Computes.divTen {n Q} (small : n < 2 ^ 64) (rax : a.gpr.get .rax = .ofNat 64 n)
theorem Computes.pop {Q} (rsp : a.gpr.get .rsp = sp)
theorem Computes.push {old Q} (rsp : a.gpr.get .rsp = sp + 8#64)
theorem length_toBytes (v : U64) : v.toBytes.length = 8 := rfl
theorem low_product (a b : U64) : Bits.slice (Sign.product .signed a b) 0 64 = a * b := by
theorem moveStack {env d} (o : Ordinary s.config r) : Sem.moveStack d env r =
theorem ofBytes_toBytes (v : U64) : Bits.ofBytes 64 v.toBytes = v :=
theorem permits_loc {space : AddressSpace} {kind la size} :
theorem Runs.loadSlot {Q} (o : Ordinary s.config r)
theorem Runs.slot {la : U64} {kind bytes Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
theorem Runs.storeSlot {old Q} (o : Ordinary s.config r)
theorem Runs.undefine {u n operands flags Q} (k : ∀ f, Q () { r with flags := f } x) :
theorem Sets.alu (op) : Sets (alu op .b64 g src) g fun t => op.apply (t.get g) (t.get src) := by
theorem Sets.imul : Sets (.arithmetic (.imul .b64 (.inPlace g) (.reg (.low src)) .set)) g
theorem Sets.mov : Sets (movReg g src) g (·.get src) :=
theorem Sets.movImm {v} : Sets (.move (.mov .b64 (.reg (.low g) (.imm v)))) g fun _ => v := by
theorem Sets.neg :
theorem Sets.not : Sets (.arithmetic (.not .b64 (.inPlace (.reg (.low g))))) g (~~~·.get g) := by
theorem stackOffset {env d} (o : Ordinary s.config r) :
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src : Gpr}
variable {sp v : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
