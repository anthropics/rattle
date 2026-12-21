# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Rechecks one crate as its author edits it: `bazel run //PACKAGE:NAME.dev`.

A build proves a crate afresh after any edit. This keeps antt's cache between runs, so antt skips most of
what hasn't changed. No build reads what it writes, so no verdict rests on that cache.
It is a trial, so it doesn't link the proofs, check the starts of statics or assemble machine code.
Its arguments go to the theorem step, such as `--only PREFIX`.
"""

load(":proofs.bzl", "ProofInfo", "antt_name", "axiom_words", "contracts_below", "crate_name", "crate_words", "limits_for", "logic_for", "read_by_contracts", "selection")

# The state lies beside the script, so `bazel clean` removes it. Only one check may use a cache at a time.
_SCRIPT = """#!/bin/bash
set -eu
state=${{RATTLE_DEV_STATE:-$0.state}}
mkdir -p "$state"
exec 9> "$state/lock"
flock 9

# A step with an axiom refuses its own file of a module that the logic has now.
cmp -s {hashes} "$state/logic" || {{ rm -rf "$state/theorem.cache"; cat {hashes} > "$state/logic"; }}

./{rattle} theorem --threads "$(nproc)" "$@" --untracked --output "$state/theorem" {common} {specs} {proofs} {root}

# A trial writes nothing, unless it ends before it begins.
[ ! -e "$state/theorem" ] || exec echo "{name} has no tests to prove."
echo "{name} passes its trial${{1:+, given $*}}. Only a build checks the rest, and gives a verdict."
"""

def _quoted(words):
    return " ".join(["'%s'" % word.replace("'", "'\\''") for word in words])

def _each(option, files):
