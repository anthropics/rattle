



  "$@" 2> "$work/errors" || status=$?
  "$RATTLE" "$1" --crate-name "$2" --library-crates "$library" --threads 8 --output "$work/$2.$1" "${@:3}"
  [ $status = 1 ] && ! grep -q "compiler bug." "$work/errors"
  libraries+=(--logic "$1=$2")
  local status=0
  shift 2
# Copyright 2026 Anthropic PBC
# fails COMMAND...: it has to exit with 1, and not for a fault of the compiler's. Its errors go to $work/errors.
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT..., where $library names the crates that count as the library's.
# What the scripts here share. Each sources it, with a scratch folder and each library's name and folder as arguments.
done
fails() {
libraries=()
logic=(--logic-hashes "$LOGIC_HASHES" "${libraries[@]}")
mkdir -p "$work"
set -euo pipefail
shift
step() {
while (($#)); do
work=$1
}
}
