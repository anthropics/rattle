





























        (cycle_leads quiet fed h.passes (fun b x => ⟨reads b x, rfl⟩) fun _ => rfl)
        (List.forall_mem_cons.2 ⟨y, old⟩)
        advanced r v := by
        bind, pure, regs, X86.Sem.cpu, Prog.bind, idle]
        cases o : r.virt.mode <;> simp only [o, Bool.and_eq_true, Bool.not_eq_true'] at calm ⊢
        d.after q = d ∧ Virt.savedAfter r q = r := by
        Prog.bind_done]
        pure, Prog.bind]
        rfl
        rfl
        run i ⟨cpu, r⟩ (advanced r v) := by
        rw [Nat.add_comm, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
        show r.virt.injected.isSome = false by simp_all [plain]]
        simp only [h.1, h.2]
        simp only [Instr.stepTrap, bind, regs, Prog.bind]
        simp only [VmxGuest.translate, Option.isNone_iff_eq_none.1 calm.2]
        Size32Up.size, Size.bits] at *
        split at whole <;> simp at * <;> omega
        unfold owesNothing at calm
        unfold Segment.contains at *
      ((singleStep i r ⟨cpu, r⟩ x.2).bind fun y => .ret y.2) = finish i ⟨cpu, r⟩ x := by
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
      (.ret (some i, { r with rip := la + Bits.ofNat 64 bytes.length })) := by
      (afterFetch run cpu r i (Bits.ofNat 64 bytes.length)) := by
      (∃ a, ok (.translate la (codeAccess r)) (.ok a) ∧ code (a, b)) ∧
      Bits.ofFlags]
      dropUndefined, codeHits, breakpoints, comparedSlots, off,
      exact (congrArg (Leads _ · _) (loud _)).mpr
      exact .bind first (ih fed h new)
      exact h
      Fetches ok code r (la + 1#64) rest
      g.deepWait.isNone && !g.vmcs.has .instructionTimeout && g.timeout.isNone
      have : i.stepTrap r ⟨cpu, r⟩ x.2 = .ret (false, x.2) := by
      have : r.cs.contains r.rip.toNat r.rip.toNat = true := by
      have := (mode.resolve_left h).2
      have := x.2
      have sum : la + Bits.ofNat 64 (rest.length + 1) = la + 1#64 + Bits.ofNat 64 rest.length := by
      have ⟨_, new, first⟩ := nextByte_leads (env := env) (r := { r with rip := la }) c x reads
      have ⟨⟨_, whole⟩, low⟩ := mode.resolve_left fun long => h (beq_iff_eq.1 long)
      obtain ⟨c, ⟨a, x, y⟩, h⟩ := h
      omega
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at idle
      Prog.bind, unwatched off, when, shadow, touched, raiseIf, virtualInterruptDue, vip,
      refine supervise_leads idle (boundary_leads idle ⟨apic, rfl⟩ ?_)
      rfl
      rw [fetch]
      rw [List.length_cons, sum]
      rw [Virt.onRequest, Virt.byGuest, regs_bind]
      rw [← same]; exact unwatched off kind
      showsIf, quirkIf, hitsAt, X86.Sem.cpu,
      simp [activeBreakpoints, breakpoints, comparedSlots, showsIf, quirkIf, none,
      simp [Segmentation.segmented, Prog.showsIf, Regs.segment, this, Segment.allows, start, bind,
      simp [singleStep, bind, pure, regs, Prog.bind, this, when]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      simp only [Prog.bind, pure, idle]
      simp only [Sem.run, Virt.muteBreakpoints, bind, regs, Prog.bind, heard]
      simp only [Size32Up.wrap, Bits.zext, BitVec.toNat_eq, BitVec.toNat_setWidth, Bits.toNat,
      simp only [Virt.afresh, bind, X86.Sem.cpu, regs, lift, modifyRegs, Prog.bind, Prog.bind_assoc,
      split
      split at this <;> cases this <;> cases r.virt.mode <;> exact ⟨rfl, rfl, rfl⟩
      unfold passes at this
      unfold Virt.answer
      VmxGuest.beforeInit, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, bne,
      watchingAccesses i.trapChoice (run i) ⟨cpu, r⟩ (advanced r v) =
      { r with rip := v, interruptShadow := .none, systemFlags.rf := false } =
      · rfl
      · rw [regs_bind]
    !g.awaitsNmiWindow r && !g.beforeInterrupt r a.preemptionTimer && a.preemptionTimer != .expired &&
    !r.systemFlags.vip && !r.efer.uaie && !r.virt.injected.isSome
    (fed : decodeBytes ⟨cpu, r.mode, apxOn r, false⟩ bytes = some i)
    (fed : decodeBytes ⟨cpu, r.mode, apxOn r, false⟩ bytes = some i)
    (fed : p.run bytes = some i) (h : Fetches ok code r la bytes)
    (found : ok (.translate r.rip (codeAccess r)) (.ok a))
    (h : Fetches ok code r r.rip bytes) (reads : Reads ok code)
    (h : Fetches ok code r r.rip bytes) (reads : Reads ok code)
    (h : Leads (fun q a => ok q a ∧ passes q = true) t u) :
    (h : Leads ok ((m env r).bind f) u) : Leads ok ((Virt.boundary none m env r).bind f) u := by
    (idle : owesNothing r a = true) (apic : ok .readApic a)
    (idle : owesNothing r a = true) (apic : ok .readApic a) :
    (length : Bits 64) : Prog Regs :=
    (m >>= k) env r = (m env r).bind fun x => k x.1 env x.2 := rfl
    (next : Leads ok (f a) u) : Leads ok (t.bind f) u := by
    (r.in64BitMode || (r.cs.base == 0#64 && r.cs.contains 0 (2 ^ 32 - 1) && la.toNat < 2 ^ 32))
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    (reads : Reads ok code) (old : ∀ y ∈ held, code y) :
    (runs : ∀ start, finish' start (some i) = i.runWithTrapsAs start (run i)) :
    (singleStep i env.start env x.2).bind fun y => .ret y.2
    (Virt.supervise (.start .active) (afterFetch Virt.run cpu r i length)).run cpu r
    cases g.vmcs.has .preemption
    cases p <;> cases fed
    cases p with
    d.watching w = [] := by
    exact .refl _
    exact h
    Fetches (fun q a => ok q a ∧ passes q = true) code r la bytes := by
    flatAt r la = true ∧
    half]
    have : activeBreakpoints ⟨cpu, r⟩ (advanced r v) = .ret (⟨[], [], []⟩, advanced r v) := by
    have idle (w) (kind : w ≠ .off) : (advanced r v).debug.watching w = [] := by
    have idle : Virt.onRequest d q env r = .ret ((), r) ∧
    have loud (m : Sem Unit) : (Virt.muteBreakpoints >>= fun _ => m).run cpu r = m.run cpu r := by
    have none : (advanced r v).debug.dr7.enables = 0#8 := by rw [← same]; exact off
    have plain : Virt.answer q env r = ask q env r := by
    Leads ok ((cycleWith finish' fun _ _ _ => true).run cpu r)
    Leads ok ((Virt.supervise d t env r).bind f) ((Virt.supervise d u env r).bind f) := by
    Leads ok (fetch (fun _ _ => true) seen held p env { r with rip := la })
    Leads ok (x86Isa cpu r .instruction) (afterFullFetch cpu r i (Bits.ofNat 64 bytes.length)) := by
    List Byte → Prop
    next h =>
    next h =>
    next h =>
    next rf => rw [← shadow, ← Bool.eq_false_iff.2 rf]
    Prog.bind_assoc]
    rcases mode with h | h <;> simp [Segmentation.start, wrap, h, Segmentation.longModeBase, Regs.segment]
    refine .ask x.1 ?_
    rfl
    rfl
    rw [bind_apply, VmxGuest.exitIfDue, regs_bind]
    rw [SvmGuest.boundary, regs_bind]
    rw [Virt.supervise, bind_apply, idle.1, idle.2.1, Prog.bind, bind_apply, plain]
    rw [VmxGuest.boundary, if_neg (by simp [idle]), regs_bind]
    rw [x86Isa, isaWithin, if_neg other, show r.before .instruction = r from rfl]
    rwa [idle.2.2]
    show Leads ok (((g.exitIfDue >>= fun _ => m) env r).bind f) u
    show Leads ok ((Virt.supervise d (k a) env (Virt.savedAfter r q)).bind f) _
    simp [beforeFetch, checkBreakpoints, memoryBreakpoint, codeBreakpoint, bind, pure, regs,
    simp [dialectOf, untagged, apxOn, bind, pure, X86.Sem.cpu, Prog.bind]
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, segment, when]
    simp [Segmentation.canonicalRange, Segmentation.lastByte, canonical]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at idle
    simp only [checkLass, bind, regs, Prog.bind, access, Bool.not_eq_true' _ ▸ allowed]
    simp only [idle, Bool.false_eq_true, if_false]
    simp only [idle, Bool.false_eq_true, if_false]
    simp only [List.length_nil, BitVec.add_zero]
    simp only [VmxGuest.beforeInterrupt, VmxGuest.beforeNmi, VmxGuest.beforeTimer,
    simp only [VmxGuest.expired, idle, Bool.and_false, Bool.false_and]
    simp only [watchingAccesses, bind, this, Prog.bind]
    split
    split
    split
    split
    split
    split
    unfold advanced
    unfold finish
    unfold Regs.addressWidth
    unfold Segmentation.linear
    Virt.started none m env r = Virt.supervised none m env r := by
    wide, same, watch, last]
    {finish' : Regs → Option Instr → Sem Unit}
    | _ => cases fed
    | next k =>
    · exact (congrArg (Leads _ · _) (loud _)).mpr (cycle_leads quiet fed h reads fun _ => rfl)
    · exact fun y m => new y (List.mem_singleton.1 m ▸ .head _)
    · exact h
    · exact new
    · exact wrap64 _
    · refine .ask apic ?_
    · rfl
    · rw [Sem.run, Virt.asGuest, started_eq idle, Virt.supervised, bind_apply, Virt.forgetInjected, regs_bind,
    · rw [← shadow]
    · simp [Segmentation.flat, Segmentation.checked, start, range]
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
  (run i ⟨cpu, r⟩ (advanced r (r.addressWidth.wrap (r.rip + length)))).bind (finish i ⟨cpu, r⟩)
  all_goals exact h
  all_goals rfl
  case svmGuest g =>
  case vmxGuest => rw [VmxGuest.startTimeout, regs_bind, calm.1.2]; rfl
  case vmxGuest g =>
  cases o : r.virt.mode <;> simp only [o, Bool.and_eq_true, Bool.not_eq_true'] at calm ⊢
  cases o : r.virt.mode <;> simp only [o] at idle ⊢
  else .ret x.2
  else afterFetch Virt.run cpu r i length
  else if r.virt.inGuest then
  else { r with rip := rip }
  exact .refl _
  exact .refl _
  generalize e : Prog.ret a = d at h
  have access : programAccess .execute env r = .ret (codeAccess r, r) := rfl
  have before : beforeFetch r ⟨cpu, r⟩ r = .ret ((), r) := by
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
  have heard : r.mutesBreakpoints = false := by simp_all [plain, Regs.mutesBreakpoints]
  have last (x : Unit × Regs) :
  have new : ∀ y ∈ (a, b) :: if Physical.aligned a 8 then [] else held, code y := by
  have parser : dialectOf r ⟨cpu, r⟩ r = .ret (⟨cpu, r.mode, apxOn r, false⟩, r) := by
  have range : Segmentation.canonicalRange r r.rip 1 = true := by
  have same (v : Bits 64) :
  have segment : Segmentation.linear r .cs r.rip 1 .execute = .ret r.rip := by
  have start : Segmentation.start r .cs r.rip = r.rip := by
  have watch (v : Bits 64) :
  have wide (v : Bits 64) : Regs.addressWidth { r with rip := v } = r.addressWidth := rfl
  have wrap : r.addressWidth.wrap r.rip = r.rip := by
  have ⟨canonical, allowed⟩ := Bool.and_eq_true_iff.1 reached
  have ⟨reached, mode⟩ := Bool.and_eq_true_iff.1 flat
  if r.runsPlainly then afterFetch Instr.run cpu r i length
  if r.systemFlags.rf then { r with rip := rip, systemFlags.rf := false }
  if x.2.systemFlags.tf || env.start.systemFlags.tf then
  induction bytes generalizing la with
  induction bytes generalizing seen held p la with
  induction h with
  induction h with
  match r.virt.mode with
  next bare => rw [x86Isa_plain bare]; exact cycle_leads quiet fed h reads fun _ => rfl
  next other =>
  obtain ⟨⟨⟨⟨⟨shadow, off⟩, touched⟩, vip⟩, untagged⟩, -⟩ := quiet
  r.interruptShadow == .none && r.debug.dr7.enables == 0#8 && !r.trapPending &&
  refine .bind (fetch_leads fed h reads nofun) ?_
  refine ⟨_, new, .ask found (.ask (reads _ new) ?_)⟩
  rw [Virt.boundary, Virt.byGuest, regs_bind]
  rw [Virt.started, bind_apply, Virt.whenVmx, Virt.byGuest, regs_bind]
  rw [← wrap] at found
  Segmentation.canonical r la && !Segmentation.lassViolation r (codeAccess r) la 1 &&
  simp [Debug.watching, Dr7.kind, off, Bits.lane, Bits.slice, Bits.zext, kind.symm]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at mode
  simp only [cycleWith, Sem.run, bind, regs, parser, Prog.bind, before,
  simp only [nextByte, locateCode, translateLinear, fetchCode, bind, regs, Prog.bind, e, access,
  simp only [plain, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at quiet
  simp only [Prog.bind, pure, modifyRegs, List.map_cons, List.drop_one, List.tail_cons, BEq.rfl]
  simp only [runs, Instr.runWithTrapsAs, bind, Prog.bind_assoc, modifyRegs, Prog.bind,
  split
  unfold afterFullFetch
  unfold owesNothing at calm
  unfold owesNothing at idle
  | .svmGuest g => !g.owesEvent && !g.nmiDue r && !g.interruptDue r && !(r.mode == .wideV86)
  | .translate _ _ | .fetch _ | .readApic => true
  | .vmxGuest g =>
  | @ask q k a _ x _ ih =>
  | [] => True
  | _ => false
  | _ => true
  | ask x _ ih => exact .ask x (ih e)
  | ask {q k a t} (answer : ok q a) (rest : Leads ok (k a) t) : Leads ok (.ask q k) t
  | b :: rest =>
  | cons _ _ ih => exact have ⟨x, ⟨_, y, z⟩, h⟩ := h; ⟨x, ⟨_, ⟨y, rfl⟩, z⟩, ih h⟩
  | cons b rest ih =>
  | nil =>
  | nil => trivial
  | refl (t) : Leads ok t t
  | refl => exact .refl _
  | refl => subst e; exact next
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))
  ⟨.execute, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
/-- Bytes that are `code` can be fetched together. -/
/-- Nothing is owed to a guest or its host before the instruction. -/
/-- Nothing to check before the fetch. -/
/-- Requests that guest mode only passes on. -/
/-- The bytes can be fetched from `la` on. -/
/-- The code segment maps this offset to itself. -/
/-- The cycle after its fetch. -/
/-- The first tree becomes the second by answers that satisfy `ok`. -/
@[inline] def afterFetch (run : Instr → Sem Unit) (cpu : CpuModel) (r : Regs) (i : Instr)
def advanced (r : Regs) (rip : Bits 64) : Regs :=
def afterFullFetch (cpu : CpuModel) (r : Regs) (i : Instr) (length : Bits 64) : Prog Regs :=
def apxOn (r : Regs) : Bool := r.cr4.osxsave && r.xcr0.apx
def codeAccess (r : Regs) : Access :=
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (r : Regs) (la : Bits 64) :
def finish (i : Instr) (env : Env) (x : Unit × Regs) : Prog Regs :=
def flatAt (r : Regs) (la : Bits 64) : Bool :=
def owesNothing (r : Regs) (a : Apic) : Bool :=
def passes : Req → Bool
def plain (r : Regs) : Bool :=
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
end X86.Fast
import X86.Chip.Claim
import X86.Proofs.Bare
import X86.Proofs.Monad
inductive Leads (ok : (q : Req) → q.Ans → Prop) : Prog α → Prog α → Prop
namespace X86.Fast
open Decode Sem
theorem bind_apply {m : Sem α} {k : α → Sem β} {env r} :
theorem boundary_leads {m : Sem Unit} {env} {r : Regs} {a u} {f : _ → Prog α}
theorem cycle_leads {run cpu r i bytes} (quiet : plain r = true)
theorem fetch_leads {env i} {bytes seen : List Byte} {p} {r : Regs} {la : Bits 64}
theorem Fetches.passes {r la bytes} (h : Fetches ok code r la bytes) :
theorem isa_leads {cpu} {r : Regs} {i bytes a} (quiet : plain r = true)
theorem Leads.bind {t : Prog α} {a} {f : α → Prog β} {u} (h : Leads ok t (.ret a))
theorem nextByte_leads {env r b a} (flat : flatAt r r.rip = true)
theorem regs_bind {k : Regs → Sem α} {env r} : (regs >>= k) env r = k r env r := rfl
theorem started_eq {m env r a} (calm : owesNothing r a = true) :
theorem supervise_leads {t u d env r a} {f : _ → Prog α} (calm : owesNothing r a = true)
theorem unwatched {d : Debug} {w} (off : d.dr7.enables = 0#8) (kind : w ≠ .off) :
theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]
variable {code : PAddr × Byte → Prop} {held : Bytes}
variable {ok : (q : Req) → q.Ans → Prop}
variable {α β : Type}
