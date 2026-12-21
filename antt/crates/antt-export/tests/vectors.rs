// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small items with their messages and digests written out, and one whole file, for whoever writes a
//! reader (`docs/export-format.md`, "Vectors").

mod common;

use antt_elab::session::kernel::core_session;
use antt_export::{file, lister};

/// Between them: level parameters and level arguments; a structural record type, a record term and
/// a projection; a declared record; an indexed family with a recursive field; path constructors with
/// faces `i = ε` and `i = j`; and, in `Vec`'s message, a node that is met twice.
const TEXT: &str = "\
id {α} : (A : Type (α + 1)) → A → A
id = λ A x. x

at1 : (A : Type 1) → A → A
at1 = λ A x. id {0} A x

record R {α} (A : Type α) : Type α where
  f : A

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pair : (x y : ℕ) → {fst : ℕ; snd : ℕ}
pair = λ x y. record {fst = x; snd = y}

first : ℕ → ℕ
first = λ n. (pair n zero).fst

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]

data D : Type 0 where
  pt : D
  sq : (i j : 𝕀) → D [i = 0 ↦ pt | i = j ↦ pt]
";

fn session() -> antt_terms::Globals {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(TEXT).expect("all are admitted");
    s.into_globals()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Compare `now` with the pinned file `name`, or write it under `ANTT_EXPORT_WRITE_VECTORS`.
