// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a match at a family whose constructors are indexed by literals. The layers that two literals share go in one step, so the elaborator's
//! cost does not grow with the literals, and the kernel's grows as a line. One step for each layer costs over a thousand steps a layer, and its square where the goal names the value.
//! `beneath` goes by injectivity at `W`, through the literal by one recursion (matches §7.3).

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "from Prim.Native.Nat use ℕ, suc

data W : ℕ → Type 0 where
  half : W HALF
  whole : W WHOLE

data P : W WHOLE → Type 0 where
  p : (x : W WHOLE) → P x

f : (x : W WHOLE) → P x
f whole = p whole

local : W WHOLE → ℕ
local x = suc (elim x [ whole ↦ 1 ])

data V : (n : ℕ) → W n → Type 0 where
  v : ℕ → V WHOLE whole

beneath : V WHOLE whole → ℕ
beneath (v k) = k
";

