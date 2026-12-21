#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A function that is passed by name keeps its contract, so a bound is no way around it.
source "$(dirname "$0")/steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

core=$(dirname "$0")/../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

callers='fn apply<F: FnOnce(u8) -> u8 + Drop>(f: F, x: u8) requires { F-FnOnce.pre f x } {}
#[total] fn any<F: FnOnce(u8) -> u8 + Unconditional>(f: F) -> u8 { f(0) }'

# Takes a crate's source, words that the errors about its function `user` have, and maybe that one's answers.
refused() {
  local source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/app.rt")
  echo "$1 $callers" > "$work/app.rt"
  proving_step contracts app "${source[@]}"

  if (($# > 2)); then
    printf '%s\n' 'from RattleGenerated.Prelude use ThisTarget' 'mod proofs ⦃this_target : ThisTarget⦄ where' 'from Rattle.app.crate.needs use user-needs' \
      'pub user {𝓁} : user-needs {𝓁}' "user = record { $3 }" > "$work/Lib.antt"
    source+=(--antt "Lib.antt=$work/Lib.antt")
  fi
  if ! fails proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${only[@]}" ||
