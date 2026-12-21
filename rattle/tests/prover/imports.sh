#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The invariants may import a module of proofs/, unless it leads to a goal or back to them.
source "$(dirname "$0")/steps.sh"

step() {
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/$1" "${logic[@]}" --untracked "${@:2}"
}

# Takes each module of proofs/ and its text.
prove() {
  local files=()
  while (($#)); do
    echo "$2" > "$work/${1//\//-}.antt"
    files+=(--antt "$1.antt=$work/${1//\//-}.antt")
    shift 2
  done
  step theorem --contracts "$work/contracts" "${files[@]}" "$work/lib.rt"
}

# Takes the file at fault, the words that the error has, and then those.
refused() {
  if ! fails prove "${@:3}" || ! grep -qF "/$1.antt" "$work/errors" || ! grep -qF "$2" "$work/errors"; then
