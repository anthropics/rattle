
        case "$line" in VmRSS:*) r=${line#VmRSS:}; r=${r% kB}; rss=$(( rss + r ));; *) ;; esac
        for t in /proc/"$p"/task/*/children; do c=""; read -r c 2>/dev/null < "$t"; next="$next $c"; done
      # shellcheck disable=SC2086 # a list of process ids, split on purpose
      # shellcheck disable=SC2086 # a list of process ids, split on purpose
      done
      done 2>/dev/null < "/proc/$p/status"
      echo "rsscap: killed at ${rss} kB resident (cap ${cap_kb} kB)" >&2
      for p in $frontier; do
      frontier=$next; [[ -n "$next" ]] && pids="$pids $next"
      kill -9 $pids 2>/dev/null
      next=""
      return 0
      set -- $next; next="$*"   # squeeze blanks; empty when no process in the frontier has children
      while read -r line; do
    # the whole descendant tree, through every thread's children list (task/*/children has no
    # trailing newline, so `read` returns 1 with the variable filled: its status is ignored)
    [[ -d "/proc/$pid" ]] || return 0
    done
    done
    fi
    for p in $pids; do
    if [[ "$rss" -gt "$cap_kb" ]]; then
    pids="$pid"; frontier="$pid"
    rss=0
    while [[ -n "$frontier" ]]; do
  done
  local p t c r line rss pids frontier next
  while sleep 0.1; do
"$@" & pid=$!
# `sleep` per tick and no other processes, so it adds well under 1% of a core to the child-CPU
# compared here reserve far more virtual memory than they touch (GHC's 1 TB heap reservation,
# Copyright 2026 Anthropic PBC
# figures /usr/bin/time reports, and the child's exit is not delayed by the poll interval); a
# GB gibibytes, kill them all with SIGKILL (CMD then exits 137) after printing "rsscap: killed at
# Lean's per-thread stacks, antt's kernel stack) and an rlimit on address space makes them fail
# process can overshoot the cap by what it allocates in 100 ms.
# rsscap.sh GB CMD…  — run CMD; if the resident memory of CMD and its descendants, summed, passes
# SPDX-License-Identifier: Apache-2.0
# to start instead of capping what they use. A background monitor reads /proc every 100 ms (one
# … kB" to stderr. Resident memory rather than an address-space rlimit, because the runtimes
#!/usr/bin/env bash
cap_kb=$(( $1 << 20 )); shift
exit "$ec"
kill "$mon" 2>/dev/null; wait "$mon" 2>/dev/null
monitor & mon=$!
monitor() {
wait "$pid" 2>/dev/null; ec=$?
}
