#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A step refuses a file that is cut, damaged or of another kind, and a verdict compares the ids of all
# that a sliced crate has, and not only of its slice.
source "$(dirname "$0")/../steps.sh"
mkdir -p "$work"/{first,second,bad}
failed=0

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"

# prove BUILD CRATE SOURCE DEPENDENCY...
prove() {
  local source=("$work/$1/$2.rt") below=() name
  echo "$3" > "$work/$1/$2.rt"
  for name in "${@:4}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
    --antt "Lib.antt=$work/Lib.antt" ${sliced:-}
}

# refused CASE MESSAGE COMMAND...
refused() {
  if ! fails "${@:3}"; then
    echo "NOT REFUSED $1"
    failed=1
  elif ! grep -qE -- "$2" "$work/errors"; then
    echo "OTHER ERROR $1: $(head -c 200 "$work/errors" | head -n 2)"
    failed=1
  fi
}

library() {
  echo "#[lang = \"prelude\"] pub mod prelude {} pub fn status() -> u8 ensures { result ≡ $1 } { $1 }"
}

step first logic lib "${logic[@]}"
sliced=--sliced
prove first lib "$(library 7)"
prove second lib "$(library 8)"
sliced=
echo 'fn main() -> u8 ensures { result ≡ 7 } { lib::status() }' > "$work/first/app.rt"

# Takes the contracts files of the library.
theorem_over() {
  proving_step first theorem app "$work/first/app.rt" --interface "$work/first/lib.interface" \
    $(printf -- '--contracts %s ' "$@") --antt "Lib.antt=$work/Lib.antt"
}

verdict_over() {
  proving_step first verdict app "$@" "$work/first/app.theorem"
}

theorem_over "$work/first/lib.contracts"
verdict_over "$work/first/lib.theorem"
cp "$work/first/lib.contracts.below" "$work/bad/lib.contracts.below"

# spoil FILE COMMAND..., where the command is given the spoiled copy.
spoil() {
  local size bad part
  size=$(stat -c %s "$1") bad=$work/bad/$(basename "$1")
  for cut in 1 7 8 9 16 40 $((size / 2)) $((size - 40)) "$size"; do
    head -c $((size - cut)) "$1" > "$bad"
    refused "$bad cut by $cut" 'damaged|in this logic' "${@:2}" "$bad"
  done
  for more in x xxxxxxxx '\0\0\0\0\0\0\0\0'; do
    { cat "$1"; printf "$more"; } > "$bad"
    refused "$bad with $more" damaged "${@:2}" "$bad"
  done
  cat "$1" "$1" > "$bad"
  refused "$bad twice" damaged "${@:2}" "$bad"

  # Each part has a line that names its module.
  for part in $(grep -abo -e '--@ module' "$1" | cut -d : -f 1); do
    cp "$1" "$bad"
    printf '\377' | dd of="$bad" bs=1 seek=$((part + 200)) conv=notrunc status=none
