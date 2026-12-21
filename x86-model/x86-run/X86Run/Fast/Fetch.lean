-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim
import X86.Proofs.Bare
import X86.Proofs.Monad

/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
namespace X86.Fast
open Decode Sem
variable {α β : Type}

/-- The first tree becomes the second by answers that satisfy `ok`. -/
inductive Leads (ok : (q : Req) → q.Ans → Prop) : Prog α → Prog α → Prop
  | refl (t) : Leads ok t t
  | ask {q k a t} (answer : ok q a) (rest : Leads ok (k a) t) : Leads ok (.ask q k) t

variable {ok : (q : Req) → q.Ans → Prop}

theorem Leads.bind {t : Prog α} {a} {f : α → Prog β} {u} (h : Leads ok t (.ret a))
    (next : Leads ok (f a) u) : Leads ok (t.bind f) u := by
  generalize e : Prog.ret a = d at h
  induction h with
  | refl => subst e; exact next
  | ask x _ ih => exact .ask x (ih e)

def codeAccess (r : Regs) : Access :=
  ⟨.execute, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩

/-- The code segment maps this offset to itself. -/
def flatAt (r : Regs) (la : Bits 64) : Bool :=
  Segmentation.canonical r la && !Segmentation.lassViolation r (codeAccess r) la 1 &&
    (r.in64BitMode || (r.cs.base == 0#64 && r.cs.contains 0 (2 ^ 32 - 1) && la.toNat < 2 ^ 32))

/-- The bytes can be fetched from `la` on. -/
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (r : Regs) (la : Bits 64) :
    List Byte → Prop
  | [] => True
  | b :: rest =>
    flatAt r la = true ∧
      (∃ a, ok (.translate la (codeAccess r)) (.ok a) ∧ code (a, b)) ∧
      Fetches ok code r (la + 1#64) rest

/-- Bytes that are `code` can be fetched together. -/
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))

variable {code : PAddr × Byte → Prop} {held : Bytes}

theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]

theorem nextByte_leads {env r b a} (flat : flatAt r r.rip = true)
    (found : ok (.translate r.rip (codeAccess r)) (.ok a))
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
  have ⟨reached, mode⟩ := Bool.and_eq_true_iff.1 flat
  have ⟨canonical, allowed⟩ := Bool.and_eq_true_iff.1 reached
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at mode
  have range : Segmentation.canonicalRange r r.rip 1 = true := by
    simp [Segmentation.canonicalRange, Segmentation.lastByte, canonical]
  have wrap : r.addressWidth.wrap r.rip = r.rip := by
    unfold Regs.addressWidth
    split
    · exact wrap64 _
    next h =>
      have := (mode.resolve_left h).2
      simp only [Size32Up.wrap, Bits.zext, BitVec.toNat_eq, BitVec.toNat_setWidth, Bits.toNat,
        Size32Up.size, Size.bits] at *
      omega
  have start : Segmentation.start r .cs r.rip = r.rip := by
    rcases mode with h | h <;> simp [Segmentation.start, wrap, h, Segmentation.longModeBase, Regs.segment]
  have segment : Segmentation.linear r .cs r.rip 1 .execute = .ret r.rip := by
    unfold Segmentation.linear
    split
    · simp [Segmentation.flat, Segmentation.checked, start, range]
    next h =>
      have ⟨⟨_, whole⟩, low⟩ := mode.resolve_left fun long => h (beq_iff_eq.1 long)
      have : r.cs.contains r.rip.toNat r.rip.toNat = true := by
        unfold Segment.contains at *
        split at whole <;> simp at * <;> omega
      simp [Segmentation.segmented, Prog.showsIf, Regs.segment, this, Segment.allows, start, bind,
        pure, Prog.bind]
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, segment, when]
  have access : programAccess .execute env r = .ret (codeAccess r, r) := rfl
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
    simp only [checkLass, bind, regs, Prog.bind, access, Bool.not_eq_true' _ ▸ allowed]
    rfl
  rw [← wrap] at found
  have new : ∀ y ∈ (a, b) :: if Physical.aligned a 8 then [] else held, code y := by
    split
    · exact fun y m => new y (List.mem_singleton.1 m ▸ .head _)
    · exact new
  simp only [nextByte, locateCode, translateLinear, fetchCode, bind, regs, Prog.bind, e, access,
    half]
  refine ⟨_, new, .ask found (.ask (reads _ new) ?_)⟩
  simp only [Prog.bind, pure, modifyRegs, List.map_cons, List.drop_one, List.tail_cons, BEq.rfl]
  exact .refl _

theorem fetch_leads {env i} {bytes seen : List Byte} {p} {r : Regs} {la : Bits 64}
    (fed : p.run bytes = some i) (h : Fetches ok code r la bytes)
    (reads : Reads ok code) (old : ∀ y ∈ held, code y) :
    Leads ok (fetch (fun _ _ => true) seen held p env { r with rip := la })
      (.ret (some i, { r with rip := la + Bits.ofNat 64 bytes.length })) := by
  induction bytes generalizing seen held p la with
  | nil =>
    cases p <;> cases fed
    simp only [List.length_nil, BitVec.add_zero]
    exact .refl _
  | cons b rest ih =>
    cases p with
    | next k =>
      obtain ⟨c, ⟨a, x, y⟩, h⟩ := h
      have sum : la + Bits.ofNat 64 (rest.length + 1) = la + 1#64 + Bits.ofNat 64 rest.length := by
        rw [Nat.add_comm, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
      rw [List.length_cons, sum]
      have ⟨_, new, first⟩ := nextByte_leads (env := env) (r := { r with rip := la }) c x reads
        (List.forall_mem_cons.2 ⟨y, old⟩)
      rw [fetch]
      exact .bind first (ih fed h new)
    | _ => cases fed

/-- Nothing to check before the fetch. -/
def plain (r : Regs) : Bool :=
  r.interruptShadow == .none && r.debug.dr7.enables == 0#8 && !r.trapPending &&
    !r.systemFlags.vip && !r.efer.uaie && !r.virt.injected.isSome

def apxOn (r : Regs) : Bool := r.cr4.osxsave && r.xcr0.apx

def finish (i : Instr) (env : Env) (x : Unit × Regs) : Prog Regs :=
  if x.2.systemFlags.tf || env.start.systemFlags.tf then
    (singleStep i env.start env x.2).bind fun y => .ret y.2
  else .ret x.2

def advanced (r : Regs) (rip : Bits 64) : Regs :=
  if r.systemFlags.rf then { r with rip := rip, systemFlags.rf := false }
  else { r with rip := rip }

/-- The cycle after its fetch. -/
@[inline] def afterFetch (run : Instr → Sem Unit) (cpu : CpuModel) (r : Regs) (i : Instr)
    (length : Bits 64) : Prog Regs :=
  (run i ⟨cpu, r⟩ (advanced r (r.addressWidth.wrap (r.rip + length)))).bind (finish i ⟨cpu, r⟩)

theorem unwatched {d : Debug} {w} (off : d.dr7.enables = 0#8) (kind : w ≠ .off) :
    d.watching w = [] := by
  simp [Debug.watching, Dr7.kind, off, Bits.lane, Bits.slice, Bits.zext, kind.symm]

theorem cycle_leads {run cpu r i bytes} (quiet : plain r = true)
    (fed : decodeBytes ⟨cpu, r.mode, apxOn r, false⟩ bytes = some i)
    (h : Fetches ok code r r.rip bytes) (reads : Reads ok code)
    {finish' : Regs → Option Instr → Sem Unit}
    (runs : ∀ start, finish' start (some i) = i.runWithTrapsAs start (run i)) :
    Leads ok ((cycleWith finish' fun _ _ _ => true).run cpu r)
      (afterFetch run cpu r i (Bits.ofNat 64 bytes.length)) := by
  simp only [plain, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at quiet
  obtain ⟨⟨⟨⟨⟨shadow, off⟩, touched⟩, vip⟩, untagged⟩, -⟩ := quiet
  have parser : dialectOf r ⟨cpu, r⟩ r = .ret (⟨cpu, r.mode, apxOn r, false⟩, r) := by
    simp [dialectOf, untagged, apxOn, bind, pure, X86.Sem.cpu, Prog.bind]
  have before : beforeFetch r ⟨cpu, r⟩ r = .ret ((), r) := by
    simp [beforeFetch, checkBreakpoints, memoryBreakpoint, codeBreakpoint, bind, pure, regs,
