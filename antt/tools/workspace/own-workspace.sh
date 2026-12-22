


      echo "Cargo.$it differs from tools/workspace/workspace.$it, which is the one that counts. Move what you want to keep there, and remove Cargo.$it." >&2
      ln -sfn tools/workspace/workspace.$it Cargo.$it
      return 2
    elif ! cmp -s tools/workspace/workspace.$it Cargo.$it; then
    fi
    if [[ -L Cargo.$it || ! -e Cargo.$it ]]; then
  [[ -f tools/workspace/workspace.toml && -f ../Cargo.toml ]] || return 0
  [[ -f tools/workspace/workspace.toml ]] || return 0
  done
  exec 9<tools/workspace
  flock --exclusive --nonblock 9 || return 0
  flock --shared 9
  flock --unlock 9
  for it in toml lock; do
  for it in toml lock; do [[ ! -L Cargo.$it ]] || rm Cargo.$it; done
  local it
  local it
#
# and workspace.lock. They are linked at antt's top for the time of a run, so that cargo takes antt's profiles, lints and lock.
# Copyright 2026 Anthropic PBC
# For scripts that run cargo: source this in antt's folder, call own_workspace first and leave_own_workspace at exit.
# shellcheck shell=bash
# SPDX-License-Identifier: Apache-2.0
# Under a larger workspace the last run to end takes them away. A killed run leaves them to the next.
# Where antt's crates are members of the workspace above, antt's own manifest and lock lie beside this file as workspace.toml
leave_own_workspace() {
own_workspace() {
}
}
