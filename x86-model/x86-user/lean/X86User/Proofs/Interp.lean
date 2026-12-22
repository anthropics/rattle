




















          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) :=
          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) := by
        by rw [next, now, show s.mem.drained _ = true from drained]; rfl⟩
        by simp [next, execute, UserMachine.setThread, UserMachine.seenBy, *]⟩
        exact .fork _ inModel ⟨rfl, admitted⟩ pinned
      (.rmw _ (serve_sound b))
      (by simp [answer, serve_complete b nofun, guardThen, known])
      (by simp [Memory.fenced, List.isEmpty_iff.1 drained])
      [kernelStep, copyOut, guardThen, copy, same]⟩
      by rw [next, now]; rfl⟩
      by simp [answerKernel, admitted]⟩
      by simp [answerKernel, serve_complete b nofun]⟩
      by simp [answerKernel, serve_complete b nofun]⟩
      by simp only [answerKernel, b, fork, inModel, if_true]⟩
      by simp only [answerKernel, spawn, ← can.1, can.2]⟩
      cases admitted : child.join s.threads.length s.kernel <;> rw [admitted] at b
      cases e <;> simp [execute, b]⟩
      cases over : (last s.kernel).status
      cases x
      exact ⟨.exec i y, fun _ _ _ _ e => by cases now.symm.trans e; exact loads,
      exact ⟨.execute i ⟨0, false, none, none⟩, trivial,
      exact ⟨.kernel i x, trivial, by simp [next, guardThen, *]⟩
      next isa h K s x =
      next isa h K s x =
      obtain ⟨ok, ⟨⟩⟩ := provided_some.1 b
      obtain ⟨y, loads, drained, rfl, rfl⟩ := exec_step b
      rfl,
      rfl, by simp [answerKernel, guardThen, ok]⟩
      rfl⟩
      rw [next, now]
      simp only [answerKernel, fork, guardThen, ← can.1, can.2, inModel, pinned]
      t = (s.afterExec i y).setThread i (.inKernel pins (k y.regs)) := by
      · cases b; exact .noFork inModel admitted
      · exact .endAll over
      · exact .endThread over (by simpa [over] using ok)
      · exact ⟨.execute i ⟨0, false, none, a⟩, trivial, by rw [next, now]; rfl⟩
      · exact ⟨.execute i ⟨a, false, none, none⟩, trivial, by rw [next, now]; rfl⟩
      · obtain ⟨pinned, ⟨⟩⟩ := provided_some.1 b
    (e : execute h K s i r d x rest = some (l, t)) : Step isa h K s l t := by
    (e : UserAnswer h K (s.seenBy K i) i r q a r' m) : ∃ x, x.Valid h K s ∧
    (stays : ∀ g x k, rest ≠ .ask (.exec g x) k) :
    (stays : ∀ g x, q ≠ .exec g x) :
    all_goals cases b <;> constructor
    by_cases leaves : ∃ g x k, rest = .ask (.exec g x) k
    case readMsr => obtain ⟨known, ⟨⟩⟩ := provided_some.1 b; exact .readMsr known
    cases (Contents.holds_place rfl).1 b.found
    cases admitted : admit s.threads.length s.kernel <;> rw [admitted] at b <;> cases b
    cases b <;> cases all
    cases e
    cases mode : r.inUserMode
    cases q
    cases reply : x.reply q <;> simp only [reply] at b
    cases step with
    cases x with
    classical
    classical
    exact (Bool.or_eq_true_iff.1 known).elim (eq_of_beq · ▸ .update (serve_sound b))
    exact .act (List.mem_of_getElem? found) (by simp_all) (Bool.and_eq_true_iff.1 ok).2 _
    exact .contest _ (bne_iff_ne.1 (Bool.and_eq_true_iff.1 ok).1) (Bool.and_eq_true_iff.1 ok).2
    exact .copyOut _ rfl (Bool.and_eq_true_iff.1 ok).1 (Bool.and_eq_true_iff.1 ok).2
    exact .kernel now (.answer (.exec _ (offered _ _ _ _ now) drained))
    exact .kernel now (work_sound b) (Bool.not_eq_true' _ ▸ unfenced)
    exact .load (.load _ ready current)
    exact .user now (.answer (.load _ offered (serve_sound b)))
    exact .user running (.answer (answer_sound b))
    exact go ⟨0, false, none, none⟩ (by simp [answer, serve_complete b nofun])
    exact go ⟨a.toNat, false, none, none⟩
    exact go ⟨k, false, a, none⟩ (congrArg (Option.bind · _) b)
    exact ⟨.act a k hit, trivial, by simp [next, guardThen, *]⟩
    exact ⟨.contest i j a, trivial, by rw [next, race, bne_iff_ne.2 other]; rfl⟩
    exact ⟨.loadUnknown i free a.toNat, any, by simp [next, now, serve_complete (s := s) b nofun]⟩
    exact ⟨.unpromised i _, fun _ _ _ _ _ e => by cases now.symm.trans e; exact b,
    exact ⟨_, ‹_›, ‹_›, rfl, rfl⟩
    exact ⟨x, by simp [kernelStep, whole, b]⟩
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, by simp [kernelStep, guardThen, *]⟩
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, by simp [answerKernel, b]⟩
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, by simp only [answerKernel, b, spawn]⟩
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, provided_some.2 ⟨b, rfl⟩⟩
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, junk⟩, rfl, by
    exact ⟨⟨fun _ => none, 0, fun _ => none, pieces, []⟩, by simp
    exact ⟨⟨fun _ => none, 0, fun y => if e : q = y then some (e ▸ a) else none, none, []⟩,
    exact ⟨⟨fun _ => none, v.toNat, fun _ => none, none, []⟩, rfl,
    exact ⟨⟨fun z => if e : y = z then some (e ▸ a) else none, 0, fun _ => none, none, []⟩,
    first | trivial | exact id | exact fun _ => rfl | exact ⟨_, rfl⟩ | nofun
    have ⟨k, _⟩ := List.getElem?_of_mem found
    KernelAnswer h K s i q a e t := by
    KernelStep h K s i pins (.ask q k) none t := by
    KernelStep h K s i pins rest e t := by
    next inModel =>
    next outside => cases b; exact .forkOutside (Bool.eq_false_iff.2 outside)
    obtain ⟨_, b, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, b, known, ⟨⟩⟩ := e
    obtain ⟨_, b, rfl, rfl, rfl⟩ := b
    obtain ⟨_, b, ⟨⟩⟩ := e
    obtain ⟨_, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, found, ok, ⟨⟩⟩ := e
    obtain ⟨_, ready, current⟩ := serve_sound b
    obtain ⟨drained, ⟨⟩⟩ := provided_some.1 e
    obtain ⟨k, b | b⟩ := internal_iff.1 b
    obtain ⟨k, b⟩ := serveMemory_iff.2 b
    obtain ⟨ok, rfl⟩ := provided_some.1 b
    obtain ⟨ok, ⟨⟩⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := b; constructor
    obtain ⟨unfenced, ⟨⟩⟩ := provided_some.1 e
    obtain ⟨x, whole, b⟩ := answerKernel_complete b fun g _ e => by subst e; exact stays _ _ _ rfl
    Option.some.injEq, leb_iff] at e
    Option.some.injEq, Prod.mk.injEq] at b
    rw [kernelStep] at b
    serve h s i e = some m := by
    split at b
    split at b <;> obtain ⟨_, ok, ⟨⟩⟩ := Option.bind_eq_some_iff.1 b
    Step isa h K s l t := by
    subst target
    ThreadMode h x { h.systemRegs root with xfd := h.xfdValue (x.getD false) } :=
    UserAnswer h K s i r q a r' m := by
    { mode with xfd := ⟨on, rfl⟩ }
    {s t : UserMachine I κ}
    | @sample _ _ x _ a =>
    | answer b => exact answer_complete now b
    | commit | syscall | fault | delayedFault =>
    | fail | unmodelled => cases b
    | interrupt => exact ⟨.interrupt i, trivial, by rw [next, now]; rfl⟩
    | pageFault cause => exact ⟨.pageFault i cause, trivial, by rw [next, now]; rfl⟩
    | signal due => exact ⟨.signal i, trivial, by rw [next, now, due]; rfl⟩
    | start j mode settled => exact ⟨.start i j _ _, ⟨mode, settled⟩, by rw [next, now]; rfl⟩
    | thread last =>
    · exact .answer (answerKernel_sound ok)
    · exact .noSpawn admitted
    · exact .spawn ⟨rfl, admitted⟩
    · exact .user running (.commit mode)
    · exact .user running (.syscall mode)
    · exact fill_sound ok
    · exact ⟨.propagate a k, trivial, by simp [next, b]⟩
    · exact ⟨.repeatStore a k, trivial, by simp [next, b]⟩
    · obtain ⟨_, admitted, ⟨⟩⟩ := Option.map_eq_some_iff.1 b; exact .receive admitted
    · obtain ⟨g, x, k, rfl⟩ := leaves
    · obtain ⟨ready, ⟨⟩⟩ := provided_some.1 b; exact .noReply ready
    · obtain ⟨x, b⟩ := work_complete b fun g x k e => leaves ⟨g, x, k, e⟩
    ∃ a, a.Valid h K s ∧ next isa h K s a = some (l, t) := by
    ∃ x, kernelStep h K s i pins x rest = some (e, t) := by
    ∃ x, x.pieces = none ∧ answerKernel h K s i x q = some (a, e, t') := by
    ∃ y, K.Loads s.kernel i g y ∧ s.mem.drained (.processor i) ∧ e = some (.notice i x) ∧
    ⟨.execute i x, trivial, by
  all_goals obtain ⟨_, b, ⟨⟩⟩ := e; constructor; exact serve_sound b
  all_goals obtain ⟨_, rfl, rfl⟩ := b; constructor
  all_goals split at e <;> try contradiction
  case act =>
  case any => obtain ⟨b, ⟨⟩⟩ := e; exact .any b
  case block => obtain ⟨b, _, rfl, rfl⟩ := b; exact .wake b
  case choice => obtain ⟨b, ⟨⟩⟩ := e; exact .choice b
  case choose => obtain ⟨_, _, ok, rfl, rfl, rfl⟩ := b; exact .choose ok
  case contest =>
  case drain => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drain b
  case drainOther => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drainOther b
  case exec => cases b
  case fetch => obtain ⟨_, b, ⟨⟩⟩ := e; exact .fetch (serveFetch_sound b)
  case flushCode => obtain ⟨b, _, rfl, rfl⟩ := b; exact .flushCode b
  case forget => cases e; exact .forget _
  case fork child =>
  case getModify | pinRead | pinLoose | peek =>
  case load =>
  case load => obtain ⟨_, b, ⟨⟩⟩ := e; exact .exact (serve_sound b)
  case platform q =>
  case prefetch => obtain ⟨_, code, allowed, ⟨⟩⟩ := e; exact .prefetch _ _ allowed code
  case propagate k => obtain ⟨_, b, ⟨⟩⟩ := e; exact .memory (internal_iff.2 ⟨k, .inl b⟩)
  case readApic | writeApic | translatePhysical | virt => cases e
  case receive q _ _ =>
  case repeatStore k => obtain ⟨_, b, ⟨⟩⟩ := e; exact .memory (internal_iff.2 ⟨k, .inr b⟩)
  case reread => obtain ⟨_, ok, ⟨⟩⟩ := e; exact .reread _ _ ok
  case rmw =>
  case rmw => obtain ⟨_, b, rfl, rfl, rfl⟩ := b; exact .rmw (serve_sound b)
  case spawn admit _ _ =>
  case store => obtain ⟨_, b, _, rfl, rfl⟩ := b; exact .store (serve_sound b)
  case stutter => cases e; exact .stutter
  case translate | persist | changeTlb => cases e; constructor
  cases a <;> simp only [next, bind, pure, Option.bind_eq_some_iff, provided_some] at e
  cases b <;> first | exact (data _ _ rfl).elim | exact a
  cases b with
  cases b with
  cases b with
  cases e with
  cases q <;> simp only [answer, bind, pure, Option.bind_eq_some_iff, provided_some,
  cases q <;> simp only [answerKernel, bind, pure, Option.bind_eq_some_iff, provided_some,
  cases q with
  cases rest with
  cases step with
  cases x <;> simp [isAbsent]
  constructor <;> dsimp only [systemRegs] <;>
  fun _ _ _ _ _ _ _ _ _ _ => ⟨next_complete, fun ⟨_, offered, e⟩ => next_sound offered e⟩
  generalize all : KernelProg.ask (.exec g x) k = rest at b
  have go (x) (b : answer h K (s.seenBy K i) i r x q = some (a, r', m)) : ∃ x, x.Valid h K s ∧
  have set {r} (mode : UserMode h r) on : UserMode h { r with xfd := h.xfdValue on } :=
  next =>
  next => cases e
  next => cases e; cases d <;> exact .user running (by constructor)
  next => cases e; exact .user running (.sample (x := .random) _)
  next => cases e; exact .user running (.sample (x := .tsc) _)
  next now =>
  next now =>
  next now =>
  next now => cases e; exact .user now (.answer (.unpromised (offered _ _ _ _ _ now)))
  next now => cases e; exact .user now (.pageFault _)
  next now => cases e; exact .user now (.start (r := ⟨_, _, _⟩) _ offered.1 offered.2)
  next now => cases e; exact .user now .interrupt
  next now => exact execute_sound now e
  next now => obtain ⟨due, ⟨⟩⟩ := provided_some.1 e; exact .user now (.signal due)
  next r =>
  obtain ⟨_, a⟩ := serveMemory_iff.2 b
  serveMemory_iff.1 ⟨_, b⟩
  split at e
  unfold execute at e
  | @act a _ found _ _ hit =>
  | @any _ a => exact go ⟨a, false, none, none⟩ (by simp [answer, guardThen, *])
  | @choice _ a => exact go ⟨0, a, none, none⟩ (by simp [answer, guardThen, *])
  | @choose y a ok =>
  | @contest i j a other race =>
  | @fetch _ a _ b =>
  | @kernel i _ rest _ _ now b unfenced =>
  | @load _ _ v b | @rmw _ _ v _ b =>
  | @load _ a _ free any b =>
  | @memory a _ b =>
  | @prefetch i la => exact ⟨.prefetch i la, trivial, by simp [next, guardThen, *]⟩
  | @readMsr _ a => exact go ⟨0, false, none, a⟩ (by simp [answer, answerPlatform, guardThen, *])
  | @receive q _ _ a _ admitted =>
  | @rmw _ _ _ a _ _ b known =>
  | @user i _ _ _ _ now step =>
  | _ => cases all
  | _ => cases b
  | _ => exact go ⟨0, false, none, none⟩ rfl
  | _ => exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, rfl⟩
  | answer b =>
  | answer b =>
  | ask =>
  | copyOut pieces target copy same =>
  | drain b | drainOther b | flushCode b | wake b | noReply b =>
  | endThread | endAll =>
  | exec => exact (stays _ _ rfl).elim
  | exit x =>
  | forget i => exact ⟨.forget i, trivial, rfl⟩
  | fork junk inModel can pinned =>
  | forkOutside b =>
  | noFork inModel b =>
  | noSpawn b =>
  | pinLoose junk => exact ⟨⟨fun _ => none, 0, fun _ => none, none, junk⟩, rfl, rfl⟩
  | reread i junk disturbed => exact ⟨.reread i junk, trivial, by rw [next, disturbed]; rfl⟩
  | resume => exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl⟩
  | ret => cases b; exact .resume
  | spawn can =>
  | store =>
  | store b =>
  | store b | fence b =>
  | stutter => exact ⟨.stutter, trivial, rfl⟩
  | unpromised b =>
  ⟨set (h.userMode root) _, by cases x <;> simp⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The interpreter takes exactly the steps of a process. -/
@[expose] public section
end X86.User
module
namespace X86.User
open User.Interp
public import X86.Proofs.Interp
public import X86User.Exec.SystemRegs
public import X86User.Proofs.Lent
public import X86User.Theorems
theorem answer_complete {r d q k a r' m} (now : s.threads.get i = .running r d (.ask q k))
theorem answer_sound {r x q a r' m} (e : answer h K s i r x q = some (a, r', m)) :
theorem answerKernel_complete {q a e t'} (b : KernelAnswer h K s i q a e t')
theorem answerKernel_sound {x q a e t} (b : answerKernel h K s i x q = some (a, e, t)) :
theorem exec_step {pins g x k e} (b : KernelStep h K s i pins (.ask (.exec g x) k) e t) :
theorem execute_sound {r d x rest l} (running : s.threads.get i = .running r d rest)
theorem fill_sound {pins pieces q k} (b : copyOut K s i pins pieces q k = some t) :
theorem next_complete {l} (step : Step isa h K s l t) :
theorem next_sound {a l} (offered : a.Valid h K s) (e : next isa h K s a = some (l, t)) :
theorem serve_complete {e m} (b : s.Serves h i e m) (data : ∀ loc v, e ≠ .fetch loc v) :
theorem serve_sound {e m} (b : serve h s i e = some m) : s.Serves h i e m :=
theorem Thread.isAbsent_iff {x : Thread I κ} : x.isAbsent = true ↔ x = .absent := by
theorem UserConfig.threadMode (h : UserConfig) (root : Nat) (x : Option Bool) :
theorem UserConfig.userMode (h : UserConfig) (root : Nat) : UserMode h (h.systemRegs root) := by
theorem userInterpreterExact : Theorems.UserInterpreterExact :=
theorem work_complete {pins rest e} (b : KernelStep h K s i pins rest e t)
theorem work_sound {pins x rest e} (b : kernelStep h K s i pins x rest = some (e, t)) :
variable {I : Interface} {κ : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
variable {i : Nat}
