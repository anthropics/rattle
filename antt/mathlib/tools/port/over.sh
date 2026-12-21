#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# over.sh TOP WORK [LEAN_NAME...]: writes drafts over the library in TOP/src to WORK/out. run.sh sets the environment and builds WORK/lean/dump.
# With names: what these need and the library lacks. With none: drafts that compare the library with Lean, and their count in WORK/held.txt.
set -euo pipefail
top=$1; cd "$2"; [ -e .mathlib-antt ] || { echo "run.sh calls this, with its WORK" >&2; exit 2; }
shift 2; here=$top/tools/port; tr=target-port/release/tr
for v in ${!TR_@}; do [ $v = TR_THREADS ] || unset $v; done
cargo build --release --offline --quiet --manifest-path "$here/Cargo.toml" --target-dir target-port
echo "== tables"
bash "$here/tables.sh" "$top"
set -a; source tables/env; set +a
rm -rf out seal held.txt unheld.txt; mkdir out
casts=$(cat tables/seal/list)
