#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Saves a file while a step of proving runs, after the step has read it. The proof mustn't pass for the new text.
source "$(dirname "$0")/steps.sh"
library=core

prove() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

# during FILE TEXT STEP ARGUMENT...: the step waits for its antt file, which it reads after the others.
during() {
  rm -f "$work/Lib.antt"
  mkfifo "$work/Lib.antt"
  prove "${@:3}" --antt "Lib.antt=$work/Lib.antt" 2> "$work/errors" &
  exec 3> "$work/Lib.antt"
  echo "$2" > "$work/saved"
  mv "$work/saved" "$work/$1"
  echo '-- none' > "$work/saved"
  mv "$work/saved" "$work/Lib.antt"
  echo '-- none' >&3
  exec 3>&-
  wait $!
}

says() {
  grep -q "$1" "$work/errors" || { echo "expected an error with: $1"; cat "$work/errors"; exit 1; }
}

step logic core "${logic[@]}"
unproved='fn main() -> u8 ensures { result ≡ 3 } { 9 }'

# With the same text, all is well.
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
during app.rt 'fn main() -> u8 { 7 }' theorem app "$work/app.rt"
prove verdict app --fuel 0 --no-fallback "$work/app.theorem"

# A file's checksum is of its own text, and not of what was parsed.
main='fn main() -> u8 { 0 }'
for text in 'fn main() -> u8 { let r#gen = 1; r#gen }' "$main // "$'\xe2\x80\x8b' \
