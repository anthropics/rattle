# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# shellcheck shell=bash
# For scripts that run cargo: source this in antt's folder, call own_workspace first and leave_own_workspace at exit.
#
# Where antt's crates are members of the workspace above, antt's own manifest and lock lie beside this file as workspace.toml
# and workspace.lock. They are linked at antt's top for the time of a run, so that cargo takes antt's profiles, lints and lock.
# Under a larger workspace the last run to end takes them away. A killed run leaves them to the next.

own_workspace() {
  [[ -f tools/workspace/workspace.toml ]] || return 0
  exec 9<tools/workspace
  flock --shared 9
  local it
  for it in toml lock; do
