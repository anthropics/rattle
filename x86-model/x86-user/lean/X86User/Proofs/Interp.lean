-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Interp
public import X86User.Exec.SystemRegs
public import X86User.Proofs.Lent
public import X86User.Theorems

/-! The interpreter takes exactly the steps of a process. -/

@[expose] public section
namespace X86.User
open User.Interp
variable {I : Interface} {κ : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
    {s t : UserMachine I κ}
variable {i : Nat}

theorem UserConfig.userMode (h : UserConfig) (root : Nat) : UserMode h (h.systemRegs root) := by
  constructor <;> dsimp only [systemRegs] <;>
    first | trivial | exact id | exact fun _ => rfl | exact ⟨_, rfl⟩ | nofun

theorem UserConfig.threadMode (h : UserConfig) (root : Nat) (x : Option Bool) :
    ThreadMode h x { h.systemRegs root with xfd := h.xfdValue (x.getD false) } :=
  have set {r} (mode : UserMode h r) on : UserMode h { r with xfd := h.xfdValue on } :=
    { mode with xfd := ⟨on, rfl⟩ }
  ⟨set (h.userMode root) _, by cases x <;> simp⟩

theorem serve_sound {e m} (b : serve h s i e = some m) : s.Serves h i e m :=
  serveMemory_iff.1 ⟨_, b⟩

theorem serve_complete {e m} (b : s.Serves h i e m) (data : ∀ loc v, e ≠ .fetch loc v) :
    serve h s i e = some m := by
  obtain ⟨_, a⟩ := serveMemory_iff.2 b
  cases b <;> first | exact (data _ _ rfl).elim | exact a

theorem answer_sound {r x q a r' m} (e : answer h K s i r x q = some (a, r', m)) :
    UserAnswer h K s i r q a r' m := by
  cases q <;> simp only [answer, bind, pure, Option.bind_eq_some_iff, provided_some,
    Option.some.injEq, leb_iff] at e
  case any => obtain ⟨b, ⟨⟩⟩ := e; exact .any b
  case choice => obtain ⟨b, ⟨⟩⟩ := e; exact .choice b
  case load => obtain ⟨_, b, ⟨⟩⟩ := e; exact .exact (serve_sound b)
  case fetch => obtain ⟨_, b, ⟨⟩⟩ := e; exact .fetch (serveFetch_sound b)
  case rmw =>
    obtain ⟨_, b, known, ⟨⟩⟩ := e
    exact (Bool.or_eq_true_iff.1 known).elim (eq_of_beq · ▸ .update (serve_sound b))
      (.rmw _ (serve_sound b))
  case translate | persist | changeTlb => cases e; constructor
  case readApic | writeApic | translatePhysical | virt => cases e
  case platform q =>
    obtain ⟨_, b, ⟨⟩⟩ := e
    cases q
    case readMsr => obtain ⟨known, ⟨⟩⟩ := provided_some.1 b; exact .readMsr known
    all_goals cases b <;> constructor
  all_goals obtain ⟨_, b, ⟨⟩⟩ := e; constructor; exact serve_sound b

theorem answer_complete {r d q k a r' m} (now : s.threads.get i = .running r d (.ask q k))
    (e : UserAnswer h K (s.seenBy K i) i r q a r' m) : ∃ x, x.Valid h K s ∧
      next isa h K s x =
          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) := by
  have go (x) (b : answer h K (s.seenBy K i) i r x q = some (a, r', m)) : ∃ x, x.Valid h K s ∧
      next isa h K s x =
          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) :=
    ⟨.execute i x, trivial, by
      rw [next, now]
      cases e <;> simp [execute, b]⟩
  cases e with
  | @any _ a => exact go ⟨a, false, none, none⟩ (by simp [answer, guardThen, *])
  | @choice _ a => exact go ⟨0, a, none, none⟩ (by simp [answer, guardThen, *])
  | unpromised b =>
    exact ⟨.unpromised i _, fun _ _ _ _ _ e => by cases now.symm.trans e; exact b,
      by rw [next, now]; rfl⟩
  | @fetch _ a _ b =>
    obtain ⟨k, b⟩ := serveMemory_iff.2 b
    exact go ⟨k, false, a, none⟩ (congrArg (Option.bind · _) b)
  | @load _ a _ free any b =>
    exact ⟨.loadUnknown i free a.toNat, any, by simp [next, now, serve_complete (s := s) b nofun]⟩
  | @rmw _ _ _ a _ _ b known =>
    cases (Contents.holds_place rfl).1 b.found
    exact go ⟨a.toNat, false, none, none⟩
      (by simp [answer, serve_complete b nofun, guardThen, known])
  | store b | fence b =>
    exact go ⟨0, false, none, none⟩ (by simp [answer, serve_complete b nofun])
  | @readMsr _ a => exact go ⟨0, false, none, a⟩ (by simp [answer, answerPlatform, guardThen, *])
  | _ => exact go ⟨0, false, none, none⟩ rfl

theorem Thread.isAbsent_iff {x : Thread I κ} : x.isAbsent = true ↔ x = .absent := by
  cases x <;> simp [isAbsent]

theorem answerKernel_sound {x q a e t} (b : answerKernel h K s i x q = some (a, e, t)) :
    KernelAnswer h K s i q a e t := by
  cases q <;> simp only [answerKernel, bind, pure, Option.bind_eq_some_iff, provided_some,
    Option.some.injEq, Prod.mk.injEq] at b
  case choose => obtain ⟨_, _, ok, rfl, rfl, rfl⟩ := b; exact .choose ok
  case load =>
    obtain ⟨_, b, rfl, rfl, rfl⟩ := b
    obtain ⟨_, ready, current⟩ := serve_sound b
    exact .load (.load _ ready current)
  case store => obtain ⟨_, b, _, rfl, rfl⟩ := b; exact .store (serve_sound b)
  case rmw => obtain ⟨_, b, rfl, rfl, rfl⟩ := b; exact .rmw (serve_sound b)
  case drain => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drain b
  case drainOther => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drainOther b
  case flushCode => obtain ⟨b, _, rfl, rfl⟩ := b; exact .flushCode b
  case block => obtain ⟨b, _, rfl, rfl⟩ := b; exact .wake b
  case spawn admit _ _ =>
    cases admitted : admit s.threads.length s.kernel <;> rw [admitted] at b <;> cases b
    · exact .noSpawn admitted
    · exact .spawn ⟨rfl, admitted⟩
  case exec => cases b
  case fork child =>
    split at b
    next inModel =>
      cases admitted : child.join s.threads.length s.kernel <;> rw [admitted] at b
      · cases b; exact .noFork inModel admitted
      · obtain ⟨pinned, ⟨⟩⟩ := provided_some.1 b
        exact .fork _ inModel ⟨rfl, admitted⟩ pinned
    next outside => cases b; exact .forkOutside (Bool.eq_false_iff.2 outside)
  case receive q _ _ =>
    cases reply : x.reply q <;> simp only [reply] at b
    · obtain ⟨ready, ⟨⟩⟩ := provided_some.1 b; exact .noReply ready
    · obtain ⟨_, admitted, ⟨⟩⟩ := Option.map_eq_some_iff.1 b; exact .receive admitted
  case getModify | pinRead | pinLoose | peek =>
    obtain ⟨rfl, rfl, rfl⟩ := b; constructor
  all_goals obtain ⟨_, rfl, rfl⟩ := b; constructor

theorem fill_sound {pins pieces q k} (b : copyOut K s i pins pieces q k = some t) :
    KernelStep h K s i pins (.ask q k) none t := by
  cases q with
  | store =>
    obtain ⟨ok, rfl⟩ := provided_some.1 b
    exact .copyOut _ rfl (Bool.and_eq_true_iff.1 ok).1 (Bool.and_eq_true_iff.1 ok).2
  | _ => cases b

theorem work_sound {pins x rest e} (b : kernelStep h K s i pins x rest = some (e, t)) :
    KernelStep h K s i pins rest e t := by
  cases rest with
  | ret => cases b; exact .resume
  | exit x =>
    cases x with
    | thread last =>
      obtain ⟨ok, ⟨⟩⟩ := provided_some.1 b
      cases over : (last s.kernel).status
      · exact .endThread over (by simpa [over] using ok)
      · exact .endAll over
    | fail | unmodelled => cases b
  | ask =>
    rw [kernelStep] at b
    split at b <;> obtain ⟨_, ok, ⟨⟩⟩ := Option.bind_eq_some_iff.1 b
    · exact fill_sound ok
    · exact .answer (answerKernel_sound ok)

theorem answerKernel_complete {q a e t'} (b : KernelAnswer h K s i q a e t')
    (stays : ∀ g x, q ≠ .exec g x) :
    ∃ x, x.pieces = none ∧ answerKernel h K s i x q = some (a, e, t') := by
