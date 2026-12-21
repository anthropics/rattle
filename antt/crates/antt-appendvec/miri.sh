



        # broken over several, or a [workspace.dependencies.libc] table
        # the tables kept whole; the libc entry kept to its end, be it one line, an inline table
        (keep || libc) && !/^[[:space:]]*(#|$)/ { print }
        /^\[/ { keep = /^\[workspace\.package\]|^\[profile\.|^\[workspace\.dependencies\.libc\]/; libc = 0 }
        /^libc[[:space:]]*=/ { libc = 1 }
        libc && !/[{\[,][[:space:]]*(#.*)?$/ { libc = 0 }' "$MANIFEST" \
      && awk '
      && awk '/^[[:space:]]*\[/ { bazel = /^\[+package\.metadata\./ } !bazel && !/^[[:space:]]*(#|$)/' crates/antt-appendvec/Cargo.toml \
      && grep -A3 '^name = "libc"$' "$LOCK" \
      && rustc --version
      | LC_ALL=C sort -z | xargs -0 sha256sum \
    find crates/antt-appendvec \( -type f -o -type l \) ! -path "$RECORD" ! -name BUILD.bazel ! -path crates/antt-appendvec/Cargo.toml -print0 \
  cargo miri test -p antt-appendvec --lib sha_ni -- --nocapture 2>&1) || { echo "$SHA_OUT"; exit 1; }
  echo "$BEFORE"
  echo "== miri, ${model%%:*}, seeds ${SEEDS}"
  echo "Miri passed on the crate with this key on $(date -u +%Y-%m-%d) ($(cargo miri --version), $(rustc --version)): cargo miri test -p antt-appendvec under Stacked Borrows and under Tree Borrows, each with ${COMMON}; then the tests of src/sha_ni.rs with -C target-feature=${SHA_FEATURES}. Written by crates/antt-appendvec/miri.sh; a claim by whoever ran it, which the gate checks for staleness and cannot check for truth."
  echo "miri.sh: the crate changed while Miri ran; nothing recorded — run it again" >&2
  echo "miri.sh: the pass for src/sha_ni.rs never came to the SHA instructions; nothing recorded" >&2
  echo "miri.sh: this toolchain lacks the miri or the rust-src component. Run: rustup component add miri rust-src. On a machine that times antt, do so under a separate RUSTUP_HOME." >&2
  echo "usage: crates/antt-appendvec/miri.sh [key]" >&2
  exit 0
  exit 1
  exit 1
  exit 2
  exit 2
  key
  MIRIFLAGS="${COMMON} ${model#*:}" cargo miri test -p antt-appendvec
  {
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
  } | sha256sum | cut -d' ' -f1
#
#
#                                       # compares it with the recorded one; needs no Miri)
#                                       # crates/antt-appendvec/miri-checked (commit it)
#   crates/antt-appendvec/miri.sh       # run; when green, record what was checked in
#   crates/antt-appendvec/miri.sh key   # print the key of the crate as it stands (devloop.sh
# (each pass warns that Miri ignores the dev profile's opt-level: expected, harmless)
# (rust-src is asked for here because cargo-miri, finding it missing, offers to install it — and
# `rustup component add miri rust-src`. On a machine that times antt use a separate RUSTUP_HOME:
# and removed after it: cargo judges freshness by file times, so in a directory another checkout
# assertions, overflow checks) and the libc entry (its features), comments apart, so that another
# both aliasing models (Stacked Borrows, Tree Borrows) with strict provenance, symbolic alignment
# checking, Miri's data-race detector and its weak-memory emulation, over sixteen scheduler
# Copyright 2026 Anthropic PBC
# counts, and so does a stray file, which errs the safe way); what the crate takes from the
# crate's new dependency there costs nobody a Miri run —; libc's locked version (the crate's one
# dependency; a second would want its stanza here too); and the compiler's version, which is
# directory. That directory is made afresh for each run, whatever the caller's CARGO_TARGET_DIR,
# does not break it; it is unset so that everything Miri builds stays under the one target
# for the CPU's SHA instructions (src/sha_ni.rs). This pass enables that code's features and runs its tests on Miri's
# has built in it can run THAT checkout's test binary, and a record would then vouch for code
# in the environment — which whoever runs this answers for.)
# is cached elsewhere.)
# Miri builds its own standard library and finds the result by cargo's classic target layout:
# Miri never saw. (Building the crate and libc anew takes seconds; Miri's own standard library
# Miri over antt-appendvec, antt's own unsafe code that antt-terms depends on: its tests run under
# Miri's and the standard library's too. (Not cargo configuration
# otherwise and that build fails ("failed to read cargo out dir"). A redirected build directory
# outside the workspace manifest — a .cargo/config.toml above it, RUSTFLAGS or CARGO_PROFILE_*
# own model of the instructions. One seed: nothing there is threaded.
# seeds. The flags are fixed here: a MIRIFLAGS of the caller's is replaced, not extended. What
# shellcheck source=/dev/null
# SPDX-License-Identifier: Apache-2.0
# the layout of the binaries. Four minutes to half an hour, by the machine's load.
# the run shows and what it cannot: docs/parallelism.md, "Tested how".
# under CI does so unasked)
# Under Miri a CPU feature counts as present only if the build enables it, so the passes above never come to the code
# What a Miri verdict is a verdict ON: every file of the crate but the record, what Bazel alone reads and the manifest's comments (this script
# WHERE: a Linux workstation or VM (it needs sha256sum, as devloop.sh does), after
# with CARGO_UNSTABLE_FINE_GRAIN_LOCKING exported (some machines do) cargo lays it out
# with rust-src present rustc embeds other source paths in every crate it builds, which moves
# workspace manifest — the [workspace.package] table (its edition), the [profile.*] tables (debug
#!/usr/bin/env bash
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml LOCK=tools/workspace/workspace.lock
BEFORE=$(key)
CARGO_TARGET_DIR=$(mktemp -d "${TMPDIR:-/tmp}/antt-appendvec-miri.XXXXXX")
cd "$(dirname "$0")/../.."
COMMON="-Zmiri-many-seeds=${SEEDS} -Zmiri-strict-provenance -Zmiri-symbolic-alignment-check"
done
echo "$SHA_OUT"
echo "== miri, src/sha_ni.rs with ${SHA_FEATURES}"
echo "miri green (antt-appendvec, both aliasing models, seeds ${SEEDS}); recorded in $RECORD: key $BEFORE"
export CARGO_TARGET_DIR
fi
fi
fi
fi
fi
for model in "stacked borrows:" "tree borrows:-Zmiri-tree-borrows"; do
if ! cargo miri --version >/dev/null 2>&1 \
if [[ "$(key)" != "$BEFORE" ]]; then
if [[ $# -eq 1 && $1 == key ]]; then
if [[ $# -ne 0 ]]; then
if grep -q "no SHA instructions" <<<"$SHA_OUT"; then
key() {
MANIFEST=Cargo.toml LOCK=Cargo.lock
own_workspace
RECORD=crates/antt-appendvec/miri-checked
SEEDS=0..16
set -euo pipefail
SHA_FEATURES="+sha,+ssse3,+sse4.1"
SHA_OUT=$(MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check" RUSTFLAGS="-C target-feature=${SHA_FEATURES}" \
source tools/workspace/own-workspace.sh
trap 'rm -rf -- "$CARGO_TARGET_DIR"; leave_own_workspace' EXIT
unset CARGO_UNSTABLE_FINE_GRAIN_LOCKING CARGO_BUILD_BUILD_DIR
{
}
} >"$RECORD"
