-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Machine.Entry
import X86.Proofs.Monad

/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
namespace X86.User.Runner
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

/-- The bytes can be fetched from `la` on, in the lower half of the addresses. -/
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (la : Bits 64) :
    List Byte → Prop
  | [] => True
  | b :: rest =>
    la.toNat < 2 ^ 47 ∧
      (∃ a, ok (.translate la ⟨.execute, .user, .b64⟩) (.ok a) ∧ code (a, b)) ∧
      Fetches ok code (la + 1#64) rest

/-- Bytes that are `code` can be fetched together. -/
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))

variable {code : PAddr × Byte → Prop} {held : Bytes}

theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]

theorem nextByte_leads {env} {r : Regs} {b a} (user : r.inUserMode = true) (long : r.mode = .long64)
    (low : r.rip.toNat < 2 ^ 47) (found : ok (.translate r.rip ⟨.execute, .user, .b64⟩) (.ok a))
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
  have wide : r.in64BitMode = true := beq_iff_eq.2 long
  have width : r.addressWidth = .b64 := if_pos wide
  have canonical : Segmentation.canonical r r.rip = true := by
    cases five : r.cr4.la57 <;>
      simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
        Nat.shiftRight_eq_div_pow, Bits.toNat] at * <;> omega
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, when, Segmentation.linear, long,
      Segmentation.flat, Segmentation.checked, Segmentation.start, Segmentation.longModeBase,
      Segmentation.canonicalRange, Segmentation.lastByte, canonical, wide, width, wrap64]
  have access : programAccess .execute env r = .ret (⟨.execute, .user, .b64⟩, r) := by
    simp [programAccess, bind, pure, regs, Prog.bind, user, width]
  have sign : r.rip.msb = false := by
    simp only [Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, Bits.toNat,
      decide_eq_false_iff_not] at *
    omega
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
    simp [checkLass, bind, pure, regs, Prog.bind, access, Segmentation.lassViolation,
      Segmentation.lastByte, Segmentation.wrongHalf, Access.isUser, sign, when, raiseIf]
  rw [← wrap64 r.rip] at found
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
    (user : r.inUserMode = true) (long : r.mode = .long64) (fed : p.run bytes = some i)
    (h : Fetches ok code la bytes)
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
