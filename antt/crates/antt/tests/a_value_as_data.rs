// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a definition computes to, as data (`antt_elab::items::KernelItems::value`).

use antt_elab::items::{Datum, KernelItems};
use antt_elab::session::{CheckOptions, check_file_with};
use antt_terms::ErrorKind;

const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌
from Prim.Native.Char use Char, char
from Prim.Native.String use String, [], ◌∷◌

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

down : ℕ → List ℕ → List ℕ
down zero rest = rest
down (suc n) rest = down n (cons (n + 255) rest)

two : List ℕ × Unit {0}
two = (down 2 nil, tt)

many : List ℕ
many = down 100000 nil

length : List ℕ → ℕ
length nil = zero
length (cons _ rest) = suc (length rest)

made : List ℕ
made = cons zero (cons (suc (1 + 1)) (cons (length (down 256 nil)) (cons (suc 18446744073709551615) nil)))

spelled : Char × String × String
spelled = (char (96 + 1) tt, char 98 tt ∷ \"c\" ∷ \"d\", [])

wide : ℕ
wide = 3 ^ 4000000000

axiom given : ℕ

stuck : List ℕ
stuck = cons given nil

above : ℕ
above = suc (suc given)
";

#[test]
fn a_value_is_listed_node_by_node_through_abstract_definitions() {
