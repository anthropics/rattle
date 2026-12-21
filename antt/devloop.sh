#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# antt devloop — the gate. This script is what "green" means here: run it before every commit and every hand-off.
#
#   ./devloop.sh               # whole workspace, every test and every step,
#                              # and the gate for the changes that "What --landing leaves out" names
#   ./devloop.sh --landing     # an ordinary landing's gate: all but what "What --landing leaves out" below lists
#   ./devloop.sh --landing --kernel   # the same, and the steps for a change to a kernel
#   ./devloop.sh antt-terms   # one crate (--landing applies to it too)
#   FMT_CHECK=1 ./devloop.sh   # reviewers: check formatting and Cargo.lock instead of rewriting them
#
# Steps, in the order of the log: the lock fits (under FMT_CHECK) -> fmt -> every debug-only check has its row -> docs/elaborator/codes/ is what the sources declare -> the editor's grammar matches the table of words -> the spelling is American -> the nesting floor's tool passes its own cases -> the tool that runs the tests passes its own cases -> the tool that pastes prints back passes its own cases -> the faults that tools/statement-faults plants still fit -> the faults that tools/match-faults plants still fit -> the tool that sweeps sketches passes its own cases -> the tool that makes long mismatches passes its own cases -> the tool that runs right texts under ladders of limits passes its own cases -> no `use` path below a library's root begins with a module of the library's top -> the test programs are built -> clippy -D warnings -> the build with a second kernel compiles -> antt-elab with each of the two audits, and their tests -> the controls of the second reading -> antt-judge's tests in its three test builds -> the release profile compiles -> the crates that Rattle links compile as Rattle builds them -> the tests of API misuse with
# debug assertions off -> test
# -> antt-appendvec and the kernels' unsafe code are unchanged since Miri last passed
# them -> the one dependency of antt-terms -> antt-judge's two, and no global state -> what the proved kernel links, and its global state -> what the elaborator's four crates link, and no global state -> addresses as keys -> antt-core links no elaborator -> unsafe code -> dependency allowlist -> trusted admission granted in one
# place -> orphan
# modules -> generated files are fresh -> every recursion checks the stack
# budget, is a loop or is excused -> private-name exposure (warn-only) -> the tool that mends private names in
# public types passes its own cases.
# The long ones run in the background and are waited for at their place in that order ("Lanes" below).
set -euo pipefail

# What --landing leaves out. The run without the flag leaves out nothing. It is the gate for a change to the cache or
# to what a check reuses after an edit, to checking on several threads, to how steps are counted, to
# a limit on stack or memory, or to code that only an audit build of antt-elab compiles. The last line of a --landing run names what it left out,
# so its log cannot be taken for the whole run's.
# 1. LANDING_SKIP: test programs, as package:test-target (a file under that package's tests/). Each one's own
#    header says what it checks. Each takes 100 to 520 s by the clock. Most check that two ways of checking the same texts agree:
#    with and without the cache, on one thread and on many.
#    Adding an entry is a reviewed, one-line change; an entry that names no test target fails the run.
# 2. tools/par-tests/landing-skip-tests.txt: single tests of a program that runs, by name. The file's head says more.
# 3. antt-elab's two audit builds and its second reading, and antt-judge's three test builds (AUDITS below).
# 4. The steps for a change to a kernel, except where OF_A_KERNEL below says otherwise.
LANDING_SKIP=(antt:schedule_oracle antt:incremental_oracle antt:library_session_oracle antt:walks_oracle
  antt:cli_process_memory antt:parallel_oracle antt:artifact_identity_oracle antt:one_session_oracle
  antt:surface_steps_oracle antt:deep_recursion antt-elab:beneath antt-elab:memory_of_a_chain_of_waits)

# Either variable replaces cargo's configured flags, those of tools/cfg/*.toml too, and cargo says nothing.
if [[ -n "${RUSTFLAGS+x}${CARGO_ENCODED_RUSTFLAGS+x}" ]]; then
  echo "devloop.sh: RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS is set. Unset it and run again: with it, the steps that use tools/cfg would test a plain build." >&2
  exit 2
fi

INVOKED_FROM="$(pwd -P)"
cd "$(dirname "$0")"

# A build directory for this checkout alone, whatever CARGO_TARGET_DIR says: checkouts that share one can test each
# other's programs. It lies in the user's cache directory, where no other user can put a program. DEVLOOP_TARGET_DIR overrides.
WS_HASH=$(pwd -P | sha256sum | cut -c1-16)
ISOLATED="${DEVLOOP_TARGET_DIR:-${XDG_CACHE_HOME:-${HOME}/.cache}/antt-devloop/${WS_HASH}}"
# (made absolute against the directory the script was invoked from: cargo resolves a relative
# target dir against each crate, and a relative ANTT_CACHE_DIR names no cache directory at all)
[[ "${ISOLATED}" = /* ]] || ISOLATED="${INVOKED_FROM}/${ISOLATED}"
export CARGO_TARGET_DIR="${ISOLATED}/target" CARGO_BUILD_BUILD_DIR="${ISOLATED}/build"
# the checked-module artifact cache (docs/packaging.md §4.3a) likewise isolated and emptied, so a
# gate never reads artifacts another build wrote nor litters ~/.cache/antt
export ANTT_CACHE_DIR="${ISOLATED}/antt-cache"
rm -rf "${ANTT_CACHE_DIR}"
echo "== build dirs: ${ISOLATED}"

LANDING=""
KERNEL=""
CRATE=""
for arg in "$@"; do
  case "$arg" in
    --landing) LANDING=1 ;;
    --kernel) KERNEL=1 ;;
    -*)
      echo "devloop.sh: unknown option $arg (there are two: --landing and --kernel)" >&2
      exit 2
      ;;
    *)
      if [[ -n "$CRATE" ]]; then
        echo "devloop.sh: at most one crate argument (got: $*)" >&2
        exit 2
      fi
      CRATE="$arg"
      ;;
  esac
done
if [[ -n "$CRATE" ]]; then SCOPE=(-p "$CRATE"); else SCOPE=(--workspace); fi

# The steps for a change to a kernel: the whole run has them, and a --landing run of the workspace when --kernel says so.
OF_A_KERNEL=""
[[ -z "$CRATE" && ( -z "$LANDING" || -n "$KERNEL" ) ]] && OF_A_KERNEL=1
# Among them are the tests of API misuse with debug assertions off, which the runs of antt-terms and antt-text have too.
API_MISUSE=""
[[ "$CRATE" == antt-terms || "$CRATE" == antt-text || -n "$OF_A_KERNEL" ]] && API_MISUSE=1
# The tests that tools/par-tests/landing-skip-tests.txt names, and the audit builds, are antt-elab's.
OF_THE_ELABORATOR=""
[[ -z "$CRATE" || "$CRATE" =~ ^antt-(elab|refiner|tactics|tree|values)$ ]] && OF_THE_ELABORATOR=1
ELAB_CUT=""
ELAB_LONG=""
if [[ -z "$CRATE" || "$CRATE" == antt-elab ]]; then
  if [[ -n "$LANDING" ]]; then ELAB_CUT=1; else ELAB_LONG=1; fi
fi

# Lanes. Each long step runs in the background, as a lane. Clippy, the audit builds, the release
# profile and the recursion audit start while the foreground builds the test programs; the tests
# start when those are built. With every lane running, a whole run peaked at 38 GB.
#   lane NAME FUNCTION   starts FUNCTION in a shell of its own and keeps what it prints
#   join NAME            waits for it, prints that where the step always stood in this log, and fails if it failed
# Where a lane does call cargo it may wait for the foreground's lock on the build directory, and the
# foreground for its: cargo says "Blocking waiting for file lock", and neither is harmed.
# If this script ends early, the lanes that still run are ended with it, each with all that it started. They
# stay in this script's process group, so whatever ends that group (timeout, for one) ends them too.
declare -A LANE_PID=()
lane() {
  mkdir -p "$ISOLATED"
  # shellcheck disable=SC2030 # LANE is meant for the lane's shell alone
  ( set -euo pipefail; LANE=$1; "$2" ) >"$ISOLATED/lane-$1.out" 2>&1 </dev/null &
  LANE_PID[$1]=$!
}
# Called first in a lane: gives its cargo directories of its own, so that it waits for no other's lock.
apart() {
  # shellcheck disable=SC2031 # this runs in the lane's shell, where LANE is set
  export CARGO_TARGET_DIR="$ISOLATED/lanes/$LANE/target" CARGO_BUILD_BUILD_DIR="$ISOLATED/lanes/$LANE/build"
}
# The same with no incremental cache, which would take gigabytes of disk.
apart_and_small() {
  apart
  export CARGO_INCREMENTAL=0
}
join() {
  local status=0
  wait "${LANE_PID[$1]}" || status=$?
  unset "LANE_PID[$1]"
  cat "$ISOLATED/lane-$1.out"
  [[ "$status" == 0 ]] || echo "devloop.sh: the step above failed (lane $1, status $status)"
  return "$status"
}
# (the parent first, so that it starts nothing new while its children are being ended)
end_with_children() {
  local child children
  children=$(pgrep -P "$1" || true)
  kill -TERM "$1" 2>/dev/null || true
  for child in $children; do end_with_children "$child"; done
}
end_lanes() {
  local pid
  for pid in "${LANE_PID[@]}"; do end_with_children "$pid"; done
}
# shellcheck source=/dev/null
source tools/workspace/own-workspace.sh
trap 'end_lanes; leave_own_workspace' EXIT
own_workspace

if [[ -n "${FMT_CHECK:-}" ]]; then
  echo "== Cargo.lock fits the manifests"
  cargo fetch --locked
fi

echo "== fmt${FMT_CHECK:+ (check only)}"
FMT_ARGS=()
[[ -n "${FMT_CHECK:-}" ]] && FMT_ARGS=(--check)
if [[ -n "$CRATE" ]]; then
  cargo fmt -p "$CRATE" -- "${FMT_ARGS[@]}"
else
  cargo fmt --all -- "${FMT_ARGS[@]}"
fi

echo "== docs/debug-only-checks.md matches the debug_assert and debug_assertions lines in the crates' sources (tools/debug-only-places/places.py)"
# A check that runs only with debug assertions guards nothing in a release build, so
# docs/debug-only-checks.md gives each debug_assert! or cfg(debug_assertions) a reason to stay.
# It builds nothing, so it stands early. --cases tests the tool itself first.
python3 tools/debug-only-places/places.py --cases
python3 tools/debug-only-places/places.py --check

echo "== docs/elaborator/codes/ is what the sources declare (tools/codes-page/codes.py)"
# The catalog of the codes of antt's findings, and of the types of their fields, is made from the declarations, doc
# comments and all. A change that adds or rewords a finding, or a type that `shaped!` declares, makes it anew:
# python3 tools/codes-page/codes.py --write
# It builds nothing, so it stands early. --cases tests the tool itself first. (A unit test holds the findings'
# pages to the tables that the compiler makes of the same declarations.)
python3 tools/codes-page/codes.py --cases
python3 tools/codes-page/codes.py --check

echo "== the editor's grammar matches the table of words, and reads the table's samples as the lexer does (tools/words/words.py)"
# The Python tools read the same table, and a unit test checks it against the lexer. This step builds nothing, so it runs early.
python3 tools/words/words.py --check

echo "== the spelling is American (tools/american/american.py)"
python3 tools/american/american.py --check

echo "== the tool that holds a floor under how deep a text may nest passes its own cases (tools/nesting-floor/floor.py --cases)"
# Stand-ins for antt show that the tool tells an antt that ran out of stack from one that stopped for
# another reason, and from a program that is not antt. It builds nothing, so it stands early. The floor
# itself is asked among the tests (crates/antt/tests/nesting_floor_tool.rs), of the build under test.
python3 tools/nesting-floor/floor.py --cases

echo "== the tool that runs the test programs side by side passes its own cases (tools/par-tests/par_tests.py --cases)"
# Stand-ins for test programs show that a failure, a signal and a program that cannot be started each fail
# the run, and that the other programs still run. It builds nothing, so it stands early.
python3 tools/par-tests/par_tests.py --cases

echo "== the tool that pastes antt's prints back into the text passes its own cases (tools/paste-back/paste_back.py --cases)"
# Texts written into the tool show that it finds a file's definitions, clauses and places for holes. A stand-in for
# antt shows that it tells whose print a refusal is about. It builds nothing and runs no antt, so it stands early.
python3 tools/paste-back/paste_back.py --cases

echo "== the faults that tools/statement-faults plants still fit this tree, and its table is whole (tools/statement-faults/run.py --self-test)"
# A whole run of the tool, which is no part of this gate, plants faults in a copy of the elaborator, each at a line
# that it finds by the line's text. A change that rewords such a line hears of it here: the tool's README says what
# to do then. This step builds nothing and runs no antt, so it stands early.
python3 tools/statement-faults/run.py --self-test

echo "== the faults that tools/match-faults plants still fit this tree, and its table is whole (tools/match-faults/run.py --self-test)"
# As the step above, for the compiler of matches (crates/antt-matches and the part of antt-elab that calls it).
python3 tools/match-faults/run.py --self-test

echo "== the tool that compares two builds on sketches passes its own cases (tools/sketch-sweep/sweep.py --cases)"
# Texts written into the tool show that it finds a file's clauses and makes each a hole. Made-up reports and stand-ins
# for antt show that it sees and names each kind of difference. It builds nothing and runs no antt, so it stands early.
python3 tools/sketch-sweep/sweep.py --cases

echo "== the tool that makes long mismatches passes its own cases (tools/long-mismatches/long_mismatches.py --cases)"
# A text written into the tool shows that it plants each kind of slip. Made-up messages show that it tells a refusal that shows
# where its two sides differ from one that cuts the place away. It builds nothing and runs no antt, so it stands early.
python3 tools/long-mismatches/long_mismatches.py --cases

echo "== the tool that runs right texts under ladders of limits passes its own cases (tools/limit-ladder/limit_ladder.py --cases)"
# Stand-ins for antt show that it fails where a right text is called refused, and that each of its controls fails a sweep
# that checked nothing: a ladder that was never met, a wrong text that is not counted. It builds nothing and runs no antt, so it stands early.
python3 tools/limit-ladder/limit_ladder.py --cases

echo "== no \`use\` path below a library's root begins with a module of the library's top (tools/own-library-paths/own_library_paths.py)"
# A path's first name is to be looked up in the scope of the module that writes it, where a module at the top
# of the library is not in scope. The tool prints each line that is to change; without --check it rewrites them. It reads the texts of the
# libraries that project files declare, and no text inside a Rust test. It builds nothing, so it stands early. --cases tests the tool first.
python3 tools/own-library-paths/own_library_paths.py --cases
# (without mathlib/, the Mathlib library)
OURS=()
for it in */; do [[ $it == mathlib/ || $it == target/ ]] || OURS+=("$it"); done
python3 tools/own-library-paths/own_library_paths.py --check --beside port/cubical cubical port/cubical/overrides "${OURS[@]}"

# What the lanes do. The log reads as if they ran in a row.
# (what of LANDING_SKIP applies to this run: all of it, or the named crate's entries)
APPLIES=()
if [[ -n "$LANDING" ]]; then
  for s in "${LANDING_SKIP[@]}"; do
    [[ -z "$CRATE" || "$CRATE" == "${s%%:*}" ]] && APPLIES+=("$s")
  done
fi
the_tests() {
  echo "== test${APPLIES:+ (--landing: without ${APPLIES[*]})}"
  # A test that bears this reason and is missing from the list would run in no gate.
  local marked listed
  marked=$(grep -RF '#[ignore = "a minute or more: devloop.sh runs it without --landing"]' crates/antt-elab/src | wc -l) || true
  listed=$(grep -c '^[a-z]' tools/par-tests/landing-skip-tests.txt)
  if [[ "$marked" -ne "$listed" ]]; then
    echo "$marked tests of antt-elab are ignored as 'devloop.sh runs it without --landing', and tools/par-tests/landing-skip-tests.txt names $listed. Add the missing name or the missing #[ignore]."
    exit 1
  fi
  # At most sixteen programs at a time: several gates may share a machine. DEVLOOP_TEST_POOL overrides.
  python3 tools/par-tests/par_tests.py run "$ISOLATED/test-programs.json" ${DEVLOOP_TEST_POOL:+--pool "$DEVLOOP_TEST_POOL"} \
    ${ELAB_CUT:+--without tools/par-tests/landing-skip-tests.txt} \
    ${ELAB_LONG:+--ignored tools/par-tests/landing-skip-tests.txt}
}
the_recursion_audit() {
  echo "== every recursion checks the stack budget, is a loop, or is excused with a reason (tools/recursion-audit)"
  # A stack overflow aborts the process. The tool reads the call graph of the kernels that ship and of the crates
  # that read or elaborate what a user writes, as the compiler resolved it. It fails on a cycle that passes through no function that checks
  # the stack budget and none that tools/recursion-audit/allowed.txt excuses, on a function that checks only
  # after it may have gone back into its cycle, and on an entry that excuses nothing. Its README says what to do.
  tools/recursion-audit/audit.sh "${ISOLATED}/recursion-audit"
  echo "   ok"
}

clippy() {
  apart
  echo "== clippy (-D warnings)"
  cargo clippy "${SCOPE[@]}" --all-targets -- -D warnings
  if [[ -n "$OF_A_KERNEL" ]]; then
    echo "== the build in which the proved kernel checks again compiles (cargo clippy --config tools/cfg/recheck.toml)"
    cargo clippy -p antt-elab --config tools/cfg/recheck.toml --lib -- -D warnings
  fi
}
audit_of_comparisons() {
  apart_and_small
  echo "== clippy, the fixtures and the ports with the audit of comparisons (tools/cfg/audit-comparisons.toml)"
  cargo clippy -p antt-values -p antt-refiner -p antt-elab --config tools/cfg/audit-comparisons.toml --all-targets -- -D warnings
  cargo test -p antt --config tools/cfg/audit-comparisons.toml --test fixture_gate --test port_gate
}
audit_of_the_read_back() {
  apart_and_small
  echo "== clippy, the tests of the elaborator's crates, the fixtures and the ports with the audit of the read-back (tools/cfg/audit-read-back.toml)"
  cargo clippy -p antt-values -p antt-refiner -p antt-tactics -p antt-elab --config tools/cfg/audit-read-back.toml --all-targets -- -D warnings
  cargo test -p antt-values -p antt-refiner -p antt-tactics --config tools/cfg/audit-read-back.toml
  cargo test -p antt --config tools/cfg/audit-read-back.toml --test fixture_gate --test port_gate
}
the_second_reading() {
  apart_and_small
  echo "== clippy, and the controls of the second reading (tools/cfg/second-reading.toml)"
  cargo clippy -p antt-matches -p antt-elab --config tools/cfg/second-reading.toml --lib -- -D warnings
  cargo build -p antt --config tools/cfg/second-reading.toml
  python3 tools/second-reading/run.py "$CARGO_TARGET_DIR/debug/antt" "$CARGO_TARGET_DIR/second-reading"
  bash tools/second-reading/fresh.sh "$CARGO_TARGET_DIR/debug/antt" "$CARGO_TARGET_DIR/second-reading-fresh" lib
}
the_judges_builds() {
  apart_and_small
  for build in plain-way lower-at-once any-unix; do
    echo "== antt-judge's tests with tools/cfg/$build.toml (docs/kernel/judge.md)"
    cargo test -p antt-judge --config "tools/cfg/$build.toml"
  done
  echo "== antt-values' tests with tools/cfg/any-unix.toml"
  cargo test -p antt-values --config tools/cfg/any-unix.toml
}
# (in the main directories: cargo locks each profile by itself, and the foreground builds no release profile)
the_release_profile() {
  echo "== the release profile compiles (cargo check --release)"
  # clippy and the tests compile with debug assertions on, and what people run and time is a release build.
  cargo check "${SCOPE[@]}" --release

  if [[ -n "$OF_THE_ELABORATOR" ]]; then
    # Rattle's build compiles these libraries with the
    # release profile's debug assertions and overflow checks; -D warnings is antt's own.
    # No other step denies warnings with debug assertions off.
    AS_RATTLE=(cargo clippy --release -p antt-appendvec -p antt-bytes -p antt-formats -p antt-ide -p antt-judge -p antt-terms -p antt-matches -p antt-text
      -p antt-tree -p antt-values -p antt-refiner -p antt-tactics -p antt-elab --lib -- -D warnings)
    echo "== the crates that Rattle links compile as Rattle builds them, without a warning (${AS_RATTLE[*]})"
    "${AS_RATTLE[@]}"
  fi

