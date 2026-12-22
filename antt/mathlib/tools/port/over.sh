
  # first which of the new definitions can unfold everywhere, then their casts
  bash "$here/seal.sh" $tr lean.dump tables/base seal $casts:own.open > seal.log 2>&1 || { echo "finding the casts failed; see $PWD/seal.log" >&2; exit 1; }
  echo "== dump"
  echo "== translate"
  echo "== translate"
  lean/dump lean.dump -i Mathlib -i Batteries -i Final -f tables/roots.txt $(printf -- '-r %s ' "$@")
  python3 "$here/link.py" held "$top" out > held.txt
  roots=$(IFS=,; echo "$*")
  TR_HELD=1 TR_SEAL=$casts run tables/library.dump
  TR_OWN_OUT=own.open TR_SEAL=$casts run lean.dump -r "$roots"
  TR_SEAL=$(cat seal/list) run lean.dump -r "$roots"
# Copyright 2026 Anthropic PBC
# over.sh TOP WORK [LEAN_NAME...]: writes drafts over the library in TOP/src to WORK/out. run.sh sets the environment and builds WORK/lean/dump.
# SPDX-License-Identifier: Apache-2.0
# With names: what these need and the library lacks. With none: drafts that compare the library with Lean, and their count in WORK/held.txt.
#!/usr/bin/env bash
bash "$here/tables.sh" "$top"
cargo build --release --offline --quiet --manifest-path "$here/Cargo.toml" --target-dir target-port
casts=$(cat tables/seal/list)
echo "== tables"
else
fi
for v in ${!TR_@}; do [ $v = TR_THREADS ] || unset $v; done
if [ $# -eq 0 ]; then
python3 "$here/link.py" drafts "$top" out
rm -rf out seal held.txt unheld.txt; mkdir out
run() { TR_EXACT=1 $tr run "$1" out tables/base "${@:2}"; }
set -a; source tables/env; set +a
set -euo pipefail
shift 2; here=$top/tools/port; tr=target-port/release/tr
top=$1; cd "$2"; [ -e .mathlib-antt ] || { echo "run.sh calls this, with its WORK" >&2; exit 2; }
