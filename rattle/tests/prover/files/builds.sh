#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict refuses theorems that aren't from one build, and an author can't name what only a theorem shows.
source "$(dirname "$0")/../steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove CRATE SOURCE DEPENDENCY...
prove() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:3}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
    --antt "Lib.antt=$work/Lib.antt" $sliced
}

prove_app() {
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" "$@" \
    --interface "$work/lib.interface" --contracts "$work/lib.contracts" \
    --interface "$work/high.interface" --contracts "$work/high.contracts"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors" || [[ -e $work/app.verdict ]]; then
