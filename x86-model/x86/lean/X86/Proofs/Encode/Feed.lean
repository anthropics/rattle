-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Encodable
public import X86.Encode.Field

/-! Parsers as functions of a list of bytes. -/

@[expose] public section
namespace X86.Decode
variable {α β : Type}

def Parser.feed : Parser α → List Byte → Option (α × List Byte)
  | .ret a, bs => some (a, bs)
  | .next k, b :: bs => (k b).feed bs
  | _, _ => none

namespace Parser

theorem feed_bind (p : Parser α) (f : α → Parser β) (bs) :
    (p.bind f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [Parser.bind, feed, ih]
  | _ => simp [Parser.bind, feed]

theorem feed_bind' (p : Parser α) (f : α → Parser β) (bs) :
    (p >>= f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := feed_bind ..
theorem feed_pure (a : α) (bs) : (pure a : Parser α).feed bs = some (a, bs) := by
  cases bs <;> rfl
theorem feed_ret (a : α) (bs) : (ret a : Parser α).feed bs = some (a, bs) := by cases bs <;> rfl
theorem feed_byte (b bs) : byte.feed (b :: bs) = some (b, bs) := feed_ret ..
theorem feed_byte_nil : byte.feed [] = none := rfl
theorem feed_require (ok bs) : (require ok).feed bs = if ok then some ((), bs) else none := by
  cases ok <;> cases bs <;> rfl
theorem feed_ite (c : Prop) [Decidable c] (p q : Parser α) (bs) :
    (if c then p else q).feed bs = if c then p.feed bs else q.feed bs := by split <;> rfl

theorem run_iff (p : Parser α) (bs a) : p.run bs = some a ↔ p.feed bs = some (a, []) := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [run, feed, ih]
  | _ => cases bs <;> simp [run, feed]

theorem feed_unlessOmitted (o) (p : Parser α) (bs) : (unlessOmitted o p).feed bs = p.feed bs := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [unlessOmitted, feed, ih]
  | invalid => cases o <;> cases bs <;> rfl
  | _ => cases bs <;> rfl

theorem run_upTo (p : Parser α) (n bs a) :
    (p.upTo n).run bs = some a ↔ p.run bs = some a ∧ bs.length ≤ n := by
  induction p generalizing bs n with
  | next k ih => cases bs <;> cases n <;> simp [upTo, run, ih]
  | _ => cases bs <;> simp [upTo, run]

theorem feed_of_orLenient {d} {p q : Parser α} {bs x} (h : (p.orLenient d q).feed bs = some x) :
    p.feed bs = some x := by
  induction p generalizing bs q with
  | next k ih =>
    simp only [orLenient] at h
    split at h
    · cases bs; · cases h
      exact ih _ h
    · exact h
    · cases bs <;> cases h
  | invalid => cases q <;> cases bs <;> cases h
