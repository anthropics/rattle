#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cross table's antt-over-time rows (bench/cross/README.md, the `real.sh` entry): antt alone on
# three pieces of real code in this tree — the surface library lib/, the cubical port's
# Cubical/Hits/S1/Base and port/collections' Finset — `antt check -j 1`, as
# fresh processes under /usr/bin/time, in run.sh's TSV format so the same reduction scripts read
# them:
#   system  case  rep  wall_s  user_s  sys_s  maxrss_kb  exit  load1  detail
# with system = the label given (default "antt-real": keep it distinct from run.sh's "antt", whose
# summary subtracts a base row these have not) and case = real-lib | real-cubical-S1Base |
# real-collections-Finset. The other systems have no counterpart for these files, so these rows
# compare antt with ITSELF across commits (label each run with its commit); they are where a
# change to realistic-code cost shows, which the synthetic conv_eval/stlc rows do not exercise
# (universe-polymorphic unfolding, interval substitution, the ports' definitions).
#
#   real.sh ANTT_BIN OUT_TSV REPS [LABEL]      (run from anywhere; ANTT_ROOT defaults to this tree)
#
# ANTT_FLAGS is passed through as in run.sh (default: the lifted step limit); MEMCAP_GB and TIMEOUT
# likewise. The port modules are checked as single files inside their project (antt finds the
# project's antt-project.json from the file's directory), so their imports are checked too, in
# one session: the row is "this module and what it needs", the unit a user waits for.
set -u
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
[[ $# -ge 3 ]] || { sed -n '2,20p' "$0"; exit 2; }
ANTT=$(realpath -e "$1") || exit 2; OUT=$(realpath -m "$2"); REPS=$3; LABEL=${4:-antt-real}
ROOT=${ANTT_ROOT:-$(realpath "$HERE/../..")}
TIMEOUT=${TIMEOUT:-600}
