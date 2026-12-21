





















      exact ih _ h
    (Encode.byte n).field lo len = n % 256 / 2 ^ lo % 2 ^ len := by
    (hq : q.patient bs) : (p.orLenient d q).feed bs = some (a, []) := by
    (if c then p else q).feed bs = if c then p.feed bs else q.feed bs := by split <;> rfl
    (p >>= f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := feed_bind ..
    (p.bind f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := by
    (p.upTo n).run bs = some a ↔ p.run bs = some a ∧ bs.length ≤ n := by
    cases bs; · cases h
    cases bs; · cases h
    cases bs; · cases h
    have := ih h; simp_all; omega
    inverted c lo len = (255 - c.toNat) / 2 ^ lo % 2 ^ len := by
    match q.accepting with
    obtain ⟨a, b, h, rfl⟩ := h
    obtain ⟨a, b, h, rfl⟩ := h
    p.feed bs = some x := by
    simp [bytes, feed_bind', feed_byte, feed_pure, Option.bind_eq_some_iff] at h
    simp [bytes, feed_bind', feed_byte, feed_pure, Option.bind_eq_some_iff] at h
    simp only [orLenient]
    simp only [orLenient] at h
    simp only [patient] at hq
    simpa using ih h
    split at h
    split at hq
    | .invalid => true
    | .next j => patient (j b) bs
    | _ => false
    · cases bs <;> cases h
    · cases bs; · cases h
    · cases hq
    · exact h
    · simp only [*]
    · simp only [*]; exact ih _ h hq
  cases bs <;> rfl
  cases ok <;> cases bs <;> rfl
  induction n generalizing bs x with
  induction n generalizing bs x with
  induction p generalizing bs n with
  induction p generalizing bs q with
  induction p generalizing bs q with
  induction p generalizing bs with
  induction p generalizing bs with
  induction p generalizing bs with
  induction xs with
  simp [Bits.bit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; rfl
  simp [Bits.field, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]
  simp [field_eq, Encode.byte]
  simp [inverted, field_eq]
  | .next k, b :: bs => (k b).feed bs
  | .ret a, bs => some (a, bs)
  | _ => cases bs <;> cases h
  | _ => cases bs <;> cases h
  | _ => cases bs <;> rfl
  | _ => cases bs <;> simp [run, feed]
  | _ => cases bs <;> simp [upTo, run]
  | _ => simp [Parser.bind, feed]
  | _, [] => true
  | _, _ => none
  | cons x xs ih => simp [bytes, feed_bind', feed_byte, ih, feed_pure]
  | invalid => cases o <;> cases bs <;> rfl
  | invalid => cases q <;> cases bs <;> cases h
  | next k ih =>
  | next k ih =>
  | next k ih => cases bs <;> cases n <;> simp [upTo, run, ih]
  | next k ih => cases bs <;> simp [Parser.bind, feed, ih]
  | next k ih => cases bs <;> simp [run, feed, ih]
  | next k ih => cases bs <;> simp [unlessOmitted, feed, ih]
  | nil => exact feed_pure ..
  | q, b :: bs =>
  | ret => exact h
  | ret => exact h
  | succ n ih =>
  | succ n ih =>
  | zero => simp [bytes, feed_pure] at h; simp [← h]
  | zero => simp [bytes, feed_pure] at h; simp [← h]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Parsers as functions of a list of bytes. -/
/-- Parsing does not end before these bytes do, unless it rejects them. -/
@[expose] public section
def Parser.feed : Parser α → List Byte → Option (α × List Byte)
def patient : Parser α → List Byte → Bool
end Parser
end X86.Decode
module
namespace Parser
namespace X86.Decode
public import X86.Decode.Encodable
public import X86.Encode.Field
theorem bit_eq (c : Byte) (i : Nat) : c.bit i = (c.toNat / 2 ^ i % 2 == 1) := by
theorem feed_bind (p : Parser α) (f : α → Parser β) (bs) :
theorem feed_bind' (p : Parser α) (f : α → Parser β) (bs) :
theorem feed_byte (b bs) : byte.feed (b :: bs) = some (b, bs) := feed_ret ..
theorem feed_byte_nil : byte.feed [] = none := rfl
theorem feed_bytes (xs bs : List Byte) : (bytes xs.length).feed (xs ++ bs) = some (xs, bs) := by
theorem feed_bytes_eq {n bs x} (h : (bytes n).feed bs = some x) : bs.length = n + x.2.length := by
theorem feed_bytes_length {n bs x} (h : (bytes n).feed bs = some x) : x.1.length = n := by
theorem feed_ite (c : Prop) [Decidable c] (p q : Parser α) (bs) :
theorem feed_of_orLenient {d} {p q : Parser α} {bs x} (h : (p.orLenient d q).feed bs = some x) :
theorem feed_orLenient {d} {p q : Parser α} {bs a} (h : p.feed bs = some (a, []))
theorem feed_pure (a : α) (bs) : (pure a : Parser α).feed bs = some (a, bs) := by
theorem feed_require (ok bs) : (require ok).feed bs = if ok then some ((), bs) else none := by
theorem feed_ret (a : α) (bs) : (ret a : Parser α).feed bs = some (a, bs) := by cases bs <;> rfl
theorem feed_unlessOmitted (o) (p : Parser α) (bs) : (unlessOmitted o p).feed bs = p.feed bs := by
theorem field_byte (n lo len : Nat) :
theorem field_eq (c : Byte) (lo len : Nat) : c.field lo len = c.toNat / 2 ^ lo % 2 ^ len := by
theorem inverted_eq (c : Byte) (lo len : Nat) :
theorem run_iff (p : Parser α) (bs a) : p.run bs = some a ↔ p.feed bs = some (a, []) := by
theorem run_upTo (p : Parser α) (n bs a) :
variable {α β : Type}
