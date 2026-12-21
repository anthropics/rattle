














































        ((s.seenBy setup.kernel i).reach setup.kernel) pins) (k a))) :=
        (ih _)
        (List.range' a part).map some := by
        have next : (la + 1#64).toNat = la.toNat + 1 := by unfold Bits.toNat at *; bv_omega
        List.range' la (size - part) ++ List.range' (la + size - part) part := by
        mem := (alter s i t ram.contents).mem.enqueue (.processor i) e }) :
        refine ih (a := a + 1) ?_ held.2 (by omega) (by simp only [List.length_cons]; omega)
        rfl
        rw [next, address_add 1 (by omega), found]
        simp only [List.length_cons] at room
        using d.fed
      ((s.setThread i (.inKernel pins (.ask q k))).seenBy setup.kernel i) i q a e u) :
      (.running r false (instructionCycle.run (setup.host.cfg.cpu 0) r)) ram := by
      (.running r false (k (.ok a))) ram := by
      (fetches found fits.2 low fits.1.2) (reads clean))) (ih (v := ⟨_, _, _, _⟩))
      (m.overwrite (loc.place new)) := by
      (transfer setup s i pins rest) := by
      (u.setThread i (.inKernel (q.pinsAfter
      .ok a := by rw [AddressSpace.translate, found]
      dsimp only
      exact .trans (one (.user alter_get (.answer (.choice (Policy.admits_pick ..))))) (ih _)
      exact .trans (one (.user alter_get (.answer (.exact (clean.alter.load _))))) (ih _)
      exact .trans (one (.user alter_get (.answer (.fetch (clean.alter.fetch _))))) (ih _)
      exact .trans (one (.user alter_get (.answer .persist))) (ih _)
      exact .trans (through clean (.user alter_get (.answer (.store (clean.alter.store ..)))))
      if all.all Option.isSome then some (all.filterMap (fun a => a) ++ rest) else none := by
      List.isEmpty_iff] at ok
      Memory.seenBy_drained clean.drained] at step
      Memory.seenBy_drained clean.drained] at step
      next => exact .start
      next found => exact .trans (translate found) (ih _)
      obtain ⟨_, _, same, e⟩ := tlb.address_eq ram acc.kind la.toNat _
      Ram.contents_write] at this ⊢
      refine .trans (held same) ?_
      refine .trans (one (.user alter_get (.answer (.update (clean.alter.update rfl ..)))) ?_) (ih _)
      refine List.ext_getElem (by simp) fun k _ inside => ?_
      rfl
      rw [address_add k (by omega), found]
      rw [e]
      rw [Nat.sub_add_cancel (by omega)]
      rw [Ram.contents_write]; rfl
      rw [Ram.read_eq]
      rw [Ram.read_eq]
      rw [show la + size - part = la + (size - part) by omega, List.range'_append_1]
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      simp only [List.length_map, List.length_range'] at inside
      simpa only [system, decodeBytes, Setup.parser, dialect, (mode _).osxsave, (mode _).xcr0.1]
      split
      Steps setup.host setup.kernel s (s.set i t) := by
      UserMachine.setThread, UserMachine.seenBy, Threads.set_set, Ram.place_eq,
      { (alter s i t ram.contents).setThread i t' with
      | cons =>
      | nil => trivial
    ((Contents.holds_place rfl).2 (by rw [Memory.seenBy_drained clean.drained]))
    (alter s i t' ram'.contents)
    (answer : KernelAnswer setup.host setup.kernel
    (by rw [Loc.oldBytes_change]; exact (Contents.holds_place rfl).2 rfl)
    (by simp [Memory.enqueue, Memory.setBuffer, get_set_self, clean.queue]) rfl
    (contents : Contents) : UserMachine interface κ :=
    (found : ((s.seenBy setup.kernel i).space setup.kernel).lookup .execute la.toNat = some a)
    (found : ((s.seenBy setup.kernel i).space setup.kernel).lookup acc.kind la.toNat = some a) :
    (held : holds ram a bytes = true) (low : la.toNat < 2 ^ 47)
    (l, none) { (alter s i t ram.contents).setThread i t' with mem := m })
    (loc.change (m.contents.read _ loc) new)
    (ok : usual (setup.system (setup.kernel.hasTiles (s.seenBy setup.kernel i).kernel i)) r = true) :
    (one (.user alter_get (.start 0 (ok.1.1 ▸ setup.userMode _) ok.1.2)))
    (room : la.toNat % 4096 + bytes.length ≤ 4096) :
    (same : m = { s.mem with contents := ram'.contents } := by rfl) :
    (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents) (l, none)
    (t' : Thread interface κ) (ram' : Ram) : Prop :=
    all_goals exact .start
    case any => exact .trans (one (.user alter_get (.answer (.any (uniform_le ..))))) (ih _)
    case choice =>
    case fence => exact .trans (fence clean) (ih _)
    case fetch =>
    case h_2 => exact .start
    case h_2 => exact ih (v := ⟨_, _, _, _⟩)
    case isFalse => exact .start
    case load =>
    case persist =>
    case rmw.lock =>
    case store =>
    case translate la acc =>
    cases located_some found
    cases located_some found
    cases located_some found
    cases located_some found
    cases missing ▸ List.all_eq_true.1 all _ (List.mem_map_of_mem inside)
    cases q <;> (try cases ‹RmwKind›) <;> unfold Runner.serve
    Clean { s.mem with contents := x } (.processor i) := ⟨clean.queue, clean.copies⟩
    clean.drained
    clean.note, Loc.newBytes_change] at this
    clean.note] at this
    dsimp only
    exact .one (.user alter_get (.answer (.fence .discardPrefetch))) clean.alter.refetch
    exact .one (.user alter_get (.answer (.fence .discardRewritten))) clean.alter.jump
    exact .start
    exact .step .start step
    exact .step .start step
    exact .step .start step
    exact .step .start step
    exact Next.burst clean (v := ⟨_, _, _, _⟩)
    exact this
    exact ⟨ok.1, ok.2⟩
    Fetches (Quiet setup i s ram r) (fun y => ram.contents.get y.1 = y.2) la bytes := by
    have := (Lts.Reachable.start.step step).step (.memory (clean.flush rfl _))
    have fits := (Option.filter_eq_some_iff.1 hit).2
    have inside : la + size - part ∈ List.range' la size := List.mem_range'_1.2 (by omega)
    have ok := (Bool.and_eq_true_iff.1 ok).1
    have parts : List.range' la size =
    have step := inKernel setup clean (pins := pins) (k := k) (.getModify (f := f))
    have step := inKernel setup clean (pins := pins) (k := k) (.pinLoose [])
    have step := inKernel setup clean (pins := pins) (k := k) (.store (clean.store ..))
    have step := inKernel setup clean (pins := pins) (k := k) .pin
    have step := inKernel setup clean (pins := pins) (k := k) .pinRead
    have tail : (List.range' (la + size - part) part).map (space.lookup kind) =
    have whole : ((List.range' a part).map some).all Option.isSome = true := by simp
    have ⟨⟨system, settled⟩, long, low⟩ := ok
    let all := (List.range' la size).map (space.lookup kind)
    let system := setup.system (setup.kernel.hasTiles (s.seenBy setup.kernel i).kernel i)
    let v := serve setup.takes r ram tlb seed rest
    let w := (runInstructions setup (setup.host.cfg.cpu 0) system v memo seed fuel).state
    List.append_nil] at this ⊢
    locate space kind la size rest =
    located x space = if x.accessible space then some (x.loc space) else none :=
    m.Serve p a (.load (loc.place (m.contents.read (8 * loc.length) loc))) m :=
    m.Serve p a (.rmw .lock (loc.change (m.contents.read _ loc) new))
    Memory.overwrite] using this
    Memory.seenBy_drained clean.drained, clean.copies,
    Next setup i s (.running r false (.ask (.fence f) k)) ram (.running r false (k ())) ram := by
    Next setup i s (.running r false (.ask (.translate la acc) k)) ram
    Next setup i s (.running r false rest) ram (.running v.saved false v.rest) v.ram := by
    Next setup i s (.running r false x) ram (.running r false y) ram := by
    Next setup i s (.running saved false (.ret r)) ram
    Next setup i s (.running v.saved false v.rest) v.ram (.running w.saved false w.rest) w.ram := by
    Next setup i s t ram t' (ram.write e.bytes) := by
    Next setup i s t ram t' ram' := by
    obtain ⟨_, _, same, e⟩ := tlb.address_eq ram .execute r.rip.toNat _
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.1 fits.1.1
    refine (if_neg fun all => ?_).symm
    refine (same now nofun).trans ?_
    refine .trans (held same) (.trans (restart ok) ?_)
    refine .trans (leads (cycle_leads (host := setup.host) ?_ settled long ?_
    refine .trans (serve clean (seed := seed) (tlb := v.tlb)) ?_
    refine .trans ?_ (ih clean)
    refine .trans ?_ (ih clean)
    refine .trans ?_ (ih clean)
    refine .trans ?_ (ih clean)
    refine .trans ?_ (ih ⟨clean.queue, clean.copies⟩)
    refine ⟨low, ⟨a, fun _ => .translate found, held.1⟩, ?_⟩
    rename_i d hit
    rename_i ok
    rename_i r ram tlb served
    rw [e]
    rw [found] at fits
    rw [served]
    rw [Steps, Split.set_machine, UserMachine.setThread, Threads.set_get present]
    rw [UserMachine.input_one (List.forall_mem_nil _)] at step
    rw [← now, ← Split.get_machine] at *
    show m.afterFetch a [] [] = m from clean.refetch] at this
    simp [Function.comp_def]
    simp only [d.counted, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
    simp only [holds, Bool.and_eq_true, beq_iff_eq, List.length_cons] at held room
    simp only [ih, parts, List.map_append, tail, List.all_append, whole, Bool.and_true]
    simp only [Split.clean, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
    simp only [Steps, Split.machine, Split.set, Live.expand_set]
    simp only [Steps, Split.machine, Split.with, Split.mem, Split.set, Live.expand_set,
    simp only [Steps, Split.set_machine]
    simp only [Steps, Split.set_machine]
    simp only [Steps, Split.set_machine]
    simp only [Steps, Split.set_machine]
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set,
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set,
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set] at step
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set] at step
    simp only [usual, Bool.and_eq_true, same_iff, settled_iff, decide_eq_true_eq] at ok
    space.lookup kind (la + k) = (space.lookup kind la).map (· + k) := by
    split
    split
    split
    Step x86Isa setup.host setup.kernel (s.setThread i (.inKernel pins (.ask q k))) (.progress i, e)
    Steps setup.host setup.kernel (s.set i (.inKernel pins rest))
    Steps setup.host setup.kernel s (runFast setup s i memo seed fuel).state := by
    unfold Runner.runInstructions
    · cases rest with
    · have mode on := (setup.userMode on).1
    · rw [system]; exact (setup.userMode _).1
  (locate_eq ..).trans (by rw [List.append_nil]; rfl)
  .kernel (Threads.get_set_self ..) (.answer answer) clean.unfenced
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, clean.queue])
  cases f with
  copies : m.prefetched.get a = []
  exact .one (.user alter_get (.answer (.fetch (clean.alter.fetch _))))
  exact .one (.user alter_get (.answer .translate))
  exact .trans (one (.user alter_get (.commit (beq_iff_eq.2 mode.ring3))))
  fun_induction locate space kind la size rest with
  fun_induction Runner.transfer setup s i pins rest with
  have : ((s.seenBy setup.kernel i).space setup.kernel).translate la acc =
  have := (Lts.Reachable.start.step step).step (.memory (clean.alter.flush rfl e))
  have := Memory.Internal.propagate (p := p) (m := m.enqueue a e) (i := a) [] e []
  have := Memory.Serve.fetch (p := p) (m := m) (i := a) loc
  have := Memory.Serve.rmw (p := p) (m := m) (i := a) .lock
  have := Memory.Serve.store (p := p) (m := m) (i := a) kind bytes
  have clean : Clean s.machine.mem (.processor i) := by
  have mode : UserMode setup.host r.system := ok.1.1 ▸ (setup.userMode _).1
  have offset : (la + k) % 4096 = la % 4096 + k := by omega
  have page : (la + k) / 4096 = la / 4096 := by omega
  have same {t} (now : s.threads.get i = t) (present : t ≠ .absent) :
  induction bytes generalizing la a with
  induction fuel generalizing v memo seed with
  induction h with
  induction rest generalizing r ram tlb seed with
  intro block held k
  Lts.Reachable (Step x86Isa setup.host setup.kernel) (alter s i t ram.contents)
  next => exact .refl
  next now =>
  next now => exact (same now nofun).trans (.transfer clean)
  Option.some.inj (Option.ite_none_right_eq_some.1 (located_eq .. ▸ found)).2.symm
  queue : m.buffer.get a = []
  refine .step .start (l := (l, none)) ?_
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  rename_i ok
  rw [Memory.dropRewritten, clean.copies]; exact clean.refetch
  rw [Memory.noteWrites, clean.copies]; exact clean.refetch
  rw [Next, same]; exact .start
  rw [← List.map_congr_left held, ← Function.comp_def, ← List.map_map]
  rw [← mode.cycle]
  rw [← this]
  rwa [Memory.fetched_fresh fun _ _ => by rw [Memory.stale, clean.copies]; rfl,
  rwa [own, show (m.land _ _).noteWrites a _ _ = (m.noteWrites a _ _).overwrite _ from rfl,
  rwa [show (m.enqueue a _).noteWrites a _ _ = (m.noteWrites a _ _).enqueue a _ from rfl,
  rwa [show m.buffer.set a [] = m.buffer by rw [← clean.queue, set_get]] at this
  simp [AddressSpace.lookup, page, offset, Function.comp_def, Nat.add_assoc]
  simp only [own, Memory.land_true, Memory.enqueue, Memory.setBuffer, Memory.overwrite, set_set,
  simp only [usual, Bool.and_eq_true, same_iff, settled_iff] at ok
  simpa only [alter, UserMachine.setThread, Threads.set_set, same] using step
  simpa only [Next, alter, UserMachine.setThread, Threads.set_set, Ram.contents_write,
  split
  split
  split at e
  unfold nothingPending at e
  unfold Runner.runFast
  { s.setThread i t with mem := { s.mem with contents } }
  | _ => exact .refl
  | _ => exact .start
  | ask q k ih =>
  | ask x _ ih => exact (x ..).trans ih
  | buffered x => exact .through clean (.user alter_get (.answer (.fence (.buffered x))))
  | case1 => rfl
  | case1 s pins buffer k _ loc found _ ih =>
  | case2 size rest _ part a found ih =>
  | case3 s pins buffer k _ loc found ih =>
  | case3 size rest _ part missing =>
  | case5 s pins buffer k _ loc found _ ih =>
  | case7 s pins a bytes k _ loc found ih =>
  | case9 s pins f k _ _ ih =>
  | cons b rest ih =>
  | discardPrefetch =>
  | discardRewritten =>
  | drain => exact .one (.user alter_get (.answer (.fence (.drain clean.alter.drained))))
  | lfence => exact .one (.user alter_get (.answer (.fence (.lfence clean.alter.unfenced))))
  | nil => trivial
  | refl => exact .start
  | succ fuel ih =>
  | zero => exact .start
  · cases e
  · exact .refl
  · rfl
  ∀ k, Next setup i s (.running r false (.ask q k)) ram (.running r false (k a)) ram
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Memory for an agent with nothing buffered or prefetched -/
/-! ## One thread of a fixed process -/
/-! ## Starting an instruction -/
/-! ## The quick tests -/
/-! The fast engine takes only steps of the process. -/
/-- `s` with another thread `i` and other contents. -/
/-- A step that buffers a store, which then leaves the store buffer. -/
/-- The process gives this answer and changes nothing else. -/
def alter (s : UserMachine interface κ) (i : Nat) (t : Thread interface κ)
def Next (s : UserMachine interface κ) (t : Thread interface κ) (ram : Ram)
def Quiet (q : Req) (a : q.Ans) : Prop :=
end Clean
end X86.User.Runner
import X86Run.Run.Engine.Burst
import X86User.Proofs.Plain
include clean
include clean
namespace Clean
namespace X86.User.Runner
omit clean
omit clean in
omit clean in
omit clean in
open Linux
structure Clean (m : Memory Nat) (a : Agent Nat) : Prop where
theorem address_add {space : AddressSpace} {kind la} (k) (room : la % 4096 + k < 4096) :
theorem alter_get {x} : (alter s i t x).threads.get i = t := Threads.get_set_self ..
theorem Clean.alter (clean : Clean s.mem (.processor i)) {x} :
theorem drained : m.drained a = true := Memory.drained_iff.2 clean.queue
theorem fetch (loc : Loc) : m.Serve p a (.fetch loc (some (loc.map m.contents.get))) m := by
theorem fetches {bytes : List Byte} {la : U64} {a : Nat}
theorem flush (own : a.isProcessor) (e) : (m.enqueue a e).Internal p a (m.overwrite e.bytes) := by
theorem inKernel (clean : Clean s.mem (.processor i)) {pins q k a e u}
theorem jump : m.dropRewritten a = m := by
theorem load (loc : Loc) :
theorem locate_eq (space kind la size rest) :
theorem located_eq (x : Buffer) (space) :
theorem located_some {x space loc} (found : located x space = some loc) : loc = x.loc space :=
theorem Next.burst {fuel memo seed} {v : View ((s.seenBy setup.kernel i).space setup.kernel)} :
theorem Next.fence {f k} :
theorem Next.held (same : ram'.contents = ram.contents) : Next setup i s t ram t ram' := by
theorem Next.leads {x y} (h : Leads (Quiet setup i s ram r) x y) :
theorem Next.one {l m} (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents)
theorem Next.restart {saved}
theorem Next.serve {rest seed} {tlb : Tlb ((s.seenBy setup.kernel i).space setup.kernel)} :
theorem Next.through {l e} (clean : Clean s.mem (.processor i))
theorem Next.translate {la acc a k}
theorem note (kind loc) : m.noteWrites a kind loc = m := by
theorem reads : Reads (Quiet setup i s ram r) fun y => ram.contents.get y.1 = y.2 := by
theorem refetch : m.setPrefetched a [] = m := by rw [Memory.setPrefetched, ← clean.copies, set_get]
theorem same_iff {x y} : same x y = true ↔ x = y := @decide_eq_true_iff _ (_)
theorem settled_iff {x} : nothingPending x = true ↔ NothingPending x := by
theorem Steps.hurry {s : RunState κ} {memo seed fuel} :
theorem Steps.transfer {s : RunState κ} {pins rest} (clean : Clean s.machine.mem (.processor i)) :
theorem store (kind bytes) : m.Serve p a (.store kind bytes) (m.enqueue a (.write kind bytes)) := by
theorem unfenced : m.fenced a = false := by rw [Memory.fenced, clean.queue]; rfl
theorem update (own : a.isProcessor) (loc : Loc) (new : loc.Value) :
variable (clean : Clean s.mem (.processor i))
variable (setup i s ram r) in
variable (setup i) in
variable (setup) in
variable {p : Profile} {m : Memory Nat} {a : Agent Nat} (clean : Clean m a)
variable {s : UserMachine interface κ} {ram ram' : Ram} {t t' : Thread interface κ} {r : Regs}
variable {κ : Type} {setup : Setup κ} {i : Nat}
