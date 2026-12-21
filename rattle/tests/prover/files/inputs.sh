#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Run by hand, a step refuses a proof that was made with other options, and a verdict refuses one that
# read an old interface.
source "$(dirname "$0")/../steps.sh"
library=lib
failed=0

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

# Each of these takes more options.
make_interfaces() {
  step interface lib "$work/lib.rt" "$@"
  step codegen-interface lib "$work/lib.rt" "$@"
}

prove_lib() {
  proving_step contracts lib "$work/lib.rt" "$@"
  proving_step theorem lib "$work/lib.rt" --contracts "$work/lib.contracts" "$@"
}

prove_app() {
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" \
    --codegen-interface "$work/lib.codegen-interface" --contracts "$work/lib.contracts" "$@"
}

verdict() {
  proving_step verdict app "$work"/{lib,app}.theorem "$@"
}

# refused CASE MESSAGE COMMAND...
refused() {
  if ! fails "${@:3}"; then
    echo "NOT REFUSED $1"
    failed=1
  elif ! grep -qE -- "$2" "$work/errors"; then
    echo "OTHER ERROR $1: $(head -n 2 "$work/errors")"
    failed=1
  fi
}

library() {
  echo "#[lang = \"prelude\"] pub mod prelude {} $1" > "$work/lib.rt"
}

# edit BEFORE AFTER APP, where the app exits with 2 over the edited library.
edit() {
  local status=0
  echo "$3" > "$work/app.rt"
  library "$1"
  make_interfaces
  library "$2"
  prove_lib
  prove_app
