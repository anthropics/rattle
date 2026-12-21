#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A body may mention something that has no statement in the logic. Its author is told what that is.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

cat > "$work/Lib.antt" << 'END'
pub from RattleOwnership.Formula use ftrue
pub from RattleOwnership.Model use Model
pub from RattleOwnership.Ends use Ends
END

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "non_null"] pub struct NonNull<T>;
#[lang = "ref_dyn"] pub struct RefDyn<'a, D>(NonNull<u8>, NonNull<()>);
#[lang = "maybe_uninit"] pub struct MaybeUninit<T>;
#[lang = "owns"] pub unsafe trait Owns {}

pub struct WithGhosts(u8);

unsafe impl<level l> Owns for WithGhosts logic l {
    ghost holds: { specs.Ends → specs.Model → Type l };
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost definition = {
        record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None }
    };
}

pub trait HasOutput { type Output; }
impl HasOutput for u8 { type Output = WithGhosts; }

pub trait Endless { type Next: Endless; }
impl Endless for u8 { type Next = u8; }
pub fn endless<T: Endless>() {}

pub fn nothing() -> MaybeUninit<u8> { nothing() }
END

step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
proving_step contracts lib --antt "Lib.antt=$work/Lib.antt" "$work/lib.rt"

# Takes a crate's source, and the theorem step's options.
prove() {
  local source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
  echo "$1" > "$work/app.rt"
  proving_step contracts app "${source[@]}" &&
    proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${@:2}"
}

# Takes a crate's source, the words that the error has, and those options.
told() {
  if ! fails prove "$1" "${@:3}" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

refused() {
  told "$1" "no proof can be generated yet for $2"
}

# In an unproved module a function may have such a signature, and then only proved callers are refused.
raw='pub mod raw {
  pub fn pass<T>(it: lib::MaybeUninit<T>) -> lib::MaybeUninit<T> { it }
  pub fn nothing() -> lib::MaybeUninit<u8> { nothing() }
}'
prove "$raw pub trait A { fn a(&self); } pub fn f<T: A>(it: &T) { it.a() }" --unproved-module raw
proving_step typing app --contracts "$work/lib.contracts" "$work/app.theorem"
