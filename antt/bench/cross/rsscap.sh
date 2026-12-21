#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# rsscap.sh GB CMD…  — run CMD; if the resident memory of CMD and its descendants, summed, passes
# GB gibibytes, kill them all with SIGKILL (CMD then exits 137) after printing "rsscap: killed at
# … kB" to stderr. Resident memory rather than an address-space rlimit, because the runtimes
# compared here reserve far more virtual memory than they touch (GHC's 1 TB heap reservation,
# Lean's per-thread stacks, antt's kernel stack) and an rlimit on address space makes them fail
# to start instead of capping what they use. A background monitor reads /proc every 100 ms (one
# `sleep` per tick and no other processes, so it adds well under 1% of a core to the child-CPU
# figures /usr/bin/time reports, and the child's exit is not delayed by the poll interval); a
# process can overshoot the cap by what it allocates in 100 ms.
cap_kb=$(( $1 << 20 )); shift
"$@" & pid=$!
monitor() {
  local p t c r line rss pids frontier next
  while sleep 0.1; do
    [[ -d "/proc/$pid" ]] || return 0
    # the whole descendant tree, through every thread's children list (task/*/children has no
    # trailing newline, so `read` returns 1 with the variable filled: its status is ignored)
    pids="$pid"; frontier="$pid"
    while [[ -n "$frontier" ]]; do
      next=""
      for p in $frontier; do
