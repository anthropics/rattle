#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Editing a proof that a crate's contracts rest on changes nothing that another crate reads. In return, the
# verdict has to refuse steps from two builds.
source "$(dirname "$0")/steps.sh"
mkdir -p "$work"/{first,second,third}

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

# An antt file with this name, and this text after the usual imports.
antt() {
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\n%s\n' "$2" > "$work/$1.antt"
  echo "$work/$1.antt"
}

tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)'

# Sets $source, from BUILD CRATE DEPENDENCY...
name_inputs() {
  local name
  source=("$work/$1/$2.rt") below=()
  for name in "${@:3}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
}

# theorem BUILD CRATE DEPENDENCY...
theorem() {
  name_inputs "$@"
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
    --antt "Lib.antt=$(antt proofs "$tactic")"
}

# prove BUILD CRATE SOURCE SPECS LAWS DEPENDENCY...
prove() {
  echo "$3" > "$work/$1/$2.rt"
  name_inputs "$1" "$2" "${@:6}"
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}" \
    --antt "Lib.antt=$(antt specs "$4")" --antt "../proofs/Impls.antt=$(antt laws "$5")"
  theorem "$1" "$2" "${@:6}"
}

# Takes theorems, each as BUILD/CRATE.
verdict() {
  proving_step first verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@")
}

