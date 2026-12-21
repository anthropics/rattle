-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Plain
import X86Run.Run.Engine.Burst

/-! The fast engine takes only steps of the process. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} {setup : Setup κ} {i : Nat}

/-! ## The quick tests -/

theorem same_iff {x y} : same x y = true ↔ x = y := @decide_eq_true_iff _ (_)

theorem settled_iff {x} : nothingPending x = true ↔ NothingPending x := by
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  unfold nothingPending at e
  split at e
  · rfl
  · cases e

theorem address_add {space : AddressSpace} {kind la} (k) (room : la % 4096 + k < 4096) :
    space.lookup kind (la + k) = (space.lookup kind la).map (· + k) := by
  have page : (la + k) / 4096 = la / 4096 := by omega
  have offset : (la + k) % 4096 = la % 4096 + k := by omega
  simp [AddressSpace.lookup, page, offset, Function.comp_def, Nat.add_assoc]

theorem locate_eq (space kind la size rest) :
    let all := (List.range' la size).map (space.lookup kind)
    locate space kind la size rest =
      if all.all Option.isSome then some (all.filterMap (fun a => a) ++ rest) else none := by
  fun_induction locate space kind la size rest with
  | case1 => rfl
  | case2 size rest _ part a found ih =>
    have tail : (List.range' (la + size - part) part).map (space.lookup kind) =
        (List.range' a part).map some := by
      refine List.ext_getElem (by simp) fun k _ inside => ?_
      simp only [List.length_map, List.length_range'] at inside
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      rw [address_add k (by omega), found]
      rfl
    have parts : List.range' la size =
        List.range' la (size - part) ++ List.range' (la + size - part) part := by
      rw [show la + size - part = la + (size - part) by omega, List.range'_append_1]
      rw [Nat.sub_add_cancel (by omega)]
    have whole : ((List.range' a part).map some).all Option.isSome = true := by simp
    simp only [ih, parts, List.map_append, tail, List.all_append, whole, Bool.and_true]
    simp [Function.comp_def]
  | case3 size rest _ part missing =>
    refine (if_neg fun all => ?_).symm
    have inside : la + size - part ∈ List.range' la size := List.mem_range'_1.2 (by omega)
    cases missing ▸ List.all_eq_true.1 all _ (List.mem_map_of_mem inside)

theorem located_eq (x : Buffer) (space) :
    located x space = if x.accessible space then some (x.loc space) else none :=
  (locate_eq ..).trans (by rw [List.append_nil]; rfl)

/-! ## Memory for an agent with nothing buffered or prefetched -/

structure Clean (m : Memory Nat) (a : Agent Nat) : Prop where
  queue : m.buffer.get a = []
  copies : m.prefetched.get a = []

namespace Clean
variable {p : Profile} {m : Memory Nat} {a : Agent Nat} (clean : Clean m a)
include clean

theorem drained : m.drained a = true := Memory.drained_iff.2 clean.queue

theorem unfenced : m.fenced a = false := by rw [Memory.fenced, clean.queue]; rfl

theorem refetch : m.setPrefetched a [] = m := by rw [Memory.setPrefetched, ← clean.copies, set_get]

theorem note (kind loc) : m.noteWrites a kind loc = m := by
  rw [Memory.noteWrites, clean.copies]; exact clean.refetch

theorem jump : m.dropRewritten a = m := by
  rw [Memory.dropRewritten, clean.copies]; exact clean.refetch

theorem fetch (loc : Loc) : m.Serve p a (.fetch loc (some (loc.map m.contents.get))) m := by
  have := Memory.Serve.fetch (p := p) (m := m) (i := a) loc
  rwa [Memory.fetched_fresh fun _ _ => by rw [Memory.stale, clean.copies]; rfl,
    Memory.seenBy_drained clean.drained, clean.copies,
    show m.afterFetch a [] [] = m from clean.refetch] at this

theorem load (loc : Loc) :
    m.Serve p a (.load (loc.place (m.contents.read (8 * loc.length) loc))) m :=
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, clean.queue])
    ((Contents.holds_place rfl).2 (by rw [Memory.seenBy_drained clean.drained]))

theorem store (kind bytes) : m.Serve p a (.store kind bytes) (m.enqueue a (.write kind bytes)) := by
  have := Memory.Serve.store (p := p) (m := m) (i := a) kind bytes
  rwa [show (m.enqueue a _).noteWrites a _ _ = (m.noteWrites a _ _).enqueue a _ from rfl,
    clean.note] at this

theorem update (own : a.isProcessor) (loc : Loc) (new : loc.Value) :
    m.Serve p a (.rmw .lock (loc.change (m.contents.read _ loc) new))
      (m.overwrite (loc.place new)) := by
  have := Memory.Serve.rmw (p := p) (m := m) (i := a) .lock
    (loc.change (m.contents.read _ loc) new)
    clean.drained
    (by rw [Loc.oldBytes_change]; exact (Contents.holds_place rfl).2 rfl)
  rwa [own, show (m.land _ _).noteWrites a _ _ = (m.noteWrites a _ _).overwrite _ from rfl,
    clean.note, Loc.newBytes_change] at this

theorem flush (own : a.isProcessor) (e) : (m.enqueue a e).Internal p a (m.overwrite e.bytes) := by
  have := Memory.Internal.propagate (p := p) (m := m.enqueue a e) (i := a) [] e []
    (by simp [Memory.enqueue, Memory.setBuffer, get_set_self, clean.queue]) rfl
  simp only [own, Memory.land_true, Memory.enqueue, Memory.setBuffer, Memory.overwrite, set_set,
    List.append_nil] at this ⊢
  rwa [show m.buffer.set a [] = m.buffer by rw [← clean.queue, set_get]] at this

end Clean

/-! ## One thread of a fixed process -/

/-- `s` with another thread `i` and other contents. -/
def alter (s : UserMachine interface κ) (i : Nat) (t : Thread interface κ)
    (contents : Contents) : UserMachine interface κ :=
  { s.setThread i t with mem := { s.mem with contents } }

variable (setup i) in
def Next (s : UserMachine interface κ) (t : Thread interface κ) (ram : Ram)
    (t' : Thread interface κ) (ram' : Ram) : Prop :=
  Lts.Reachable (Step x86Isa setup.host setup.kernel) (alter s i t ram.contents)
    (alter s i t' ram'.contents)

variable {s : UserMachine interface κ} {ram ram' : Ram} {t t' : Thread interface κ} {r : Regs}

theorem alter_get {x} : (alter s i t x).threads.get i = t := Threads.get_set_self ..

theorem Clean.alter (clean : Clean s.mem (.processor i)) {x} :
    Clean { s.mem with contents := x } (.processor i) := ⟨clean.queue, clean.copies⟩

theorem Next.one {l m} (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents)
    (l, none) { (alter s i t ram.contents).setThread i t' with mem := m })
    (same : m = { s.mem with contents := ram'.contents } := by rfl) :
    Next setup i s t ram t' ram' := by
  refine .step .start (l := (l, none)) ?_
  simpa only [alter, UserMachine.setThread, Threads.set_set, same] using step

/-- A step that buffers a store, which then leaves the store buffer. -/
theorem Next.through {l e} (clean : Clean s.mem (.processor i))
    (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents) (l, none)
      { (alter s i t ram.contents).setThread i t' with
        mem := (alter s i t ram.contents).mem.enqueue (.processor i) e }) :
    Next setup i s t ram t' (ram.write e.bytes) := by
  have := (Lts.Reachable.start.step step).step (.memory (clean.alter.flush rfl e))
  simpa only [Next, alter, UserMachine.setThread, Threads.set_set, Ram.contents_write,
    Memory.overwrite] using this

theorem Next.translate {la acc a k}
    (found : ((s.seenBy setup.kernel i).space setup.kernel).lookup acc.kind la.toNat = some a) :
    Next setup i s (.running r false (.ask (.translate la acc) k)) ram
      (.running r false (k (.ok a))) ram := by
  have : ((s.seenBy setup.kernel i).space setup.kernel).translate la acc =
      .ok a := by rw [AddressSpace.translate, found]
  rw [← this]
  exact .one (.user alter_get (.answer .translate))

theorem Next.held (same : ram'.contents = ram.contents) : Next setup i s t ram t ram' := by
  rw [Next, same]; exact .start

variable (clean : Clean s.mem (.processor i))
include clean

theorem Next.fence {f k} :
    Next setup i s (.running r false (.ask (.fence f) k)) ram (.running r false (k ())) ram := by
  cases f with
  | buffered x => exact .through clean (.user alter_get (.answer (.fence (.buffered x))))
  | lfence => exact .one (.user alter_get (.answer (.fence (.lfence clean.alter.unfenced))))
  | drain => exact .one (.user alter_get (.answer (.fence (.drain clean.alter.drained))))
  | discardPrefetch =>
    exact .one (.user alter_get (.answer (.fence .discardPrefetch))) clean.alter.refetch
  | discardRewritten =>
    exact .one (.user alter_get (.answer (.fence .discardRewritten))) clean.alter.jump

theorem Next.serve {rest seed} {tlb : Tlb ((s.seenBy setup.kernel i).space setup.kernel)} :
    let v := serve setup.takes r ram tlb seed rest
    Next setup i s (.running r false rest) ram (.running v.saved false v.rest) v.ram := by
  induction rest generalizing r ram tlb seed with
  | ask q k ih =>
    cases q <;> (try cases ‹RmwKind›) <;> unfold Runner.serve
    case any => exact .trans (one (.user alter_get (.answer (.any (uniform_le ..))))) (ih _)
    case choice =>
      exact .trans (one (.user alter_get (.answer (.choice (Policy.admits_pick ..))))) (ih _)
    case translate la acc =>
      obtain ⟨_, _, same, e⟩ := tlb.address_eq ram acc.kind la.toNat _
      rw [e]
      refine .trans (held same) ?_
      dsimp only
