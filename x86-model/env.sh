#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# env.sh [COMMAND...] runs a command, or else a shell, with the antt in ANTT_HOME, a folder with lib
# and either bin/antt or target/release/antt.
# Sourcing this file would end or replace the caller's shell.
(return 0 2> /dev/null) && { echo "Run env.sh as a command, not with source or sh." >&2; return 1; }
set -eo pipefail

# The antt projects mount their libraries through this link.
link=$(dirname "$0")/antt.lib
if [[ -n $ANTT_HOME ]]; then
  bin=$ANTT_HOME/bin
  [[ -x $bin/antt ]] || bin=$ANTT_HOME/target/release
  [[ $ANTT_HOME == /* && -x $bin/antt && -d $ANTT_HOME/lib/native ]] ||
