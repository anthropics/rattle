

    { echo "ANTT_HOME is $ANTT_HOME. Unset it, or give the absolute path of a folder with lib/native, and bin/antt or target/release/antt." >&2; exit 1; }
  [[ $ANTT_HOME == /* && -x $bin/antt && -d $ANTT_HOME/lib/native ]] ||
  [[ $link -ef $ANTT_HOME/lib ]] || { rm -f "$link"; ln -sfn "$ANTT_HOME/lib" "$link"; }
  [[ -x $bin/antt ]] || bin=$ANTT_HOME/target/release
  bin=$ANTT_HOME/bin
  echo "antt will not find its libraries: set ANTT_HOME and run env.sh again to link them." >&2
  echo "There is no command $1. For Lean, install elan. For antt, set ANTT_HOME." >&2
  echo "usage: env.sh [COMMAND...]" >&2
  exit 127
  PATH=$bin:$PATH
# and either bin/antt or target/release/antt.
# Copyright 2026 Anthropic PBC
# env.sh [COMMAND...] runs a command, or else a shell, with the antt in ANTT_HOME, a folder with lib
# Sourcing this file would end or replace the caller's shell.
# SPDX-License-Identifier: Apache-2.0
# The antt projects mount their libraries through this link.
#!/usr/bin/env bash
(($#)) || echo "New shell with antt from ${ANTT_HOME:-PATH}. Type exit to leave." >&2
(return 0 2> /dev/null) && { echo "Run env.sh as a command, not with source or sh." >&2; return 1; }
elif [[ ! -e $link && ${1:-antt} == antt ]]; then
exec "${@:-${SHELL:-sh}}"
fi
fi
if (($#)) && ! type -P -- "$1" > /dev/null; then
if [[ -n $ANTT_HOME ]]; then
link=$(dirname "$0")/antt.lib
set -eo pipefail
