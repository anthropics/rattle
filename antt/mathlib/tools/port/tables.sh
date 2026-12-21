#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# tables.sh TOP: rebuilds, in the folder tables, the dumps, the casts and the interface that client and held need.
# over.sh calls it in WORK, with the programs built. tables/env then has the translator's settings for a run over the library.
set -euo pipefail
[ -e .mathlib-antt ] || { echo "over.sh calls this, in WORK" >&2; exit 2; }
top=$1; here=$top/tools/port; tr=target-port/release/tr; dump=lean/dump; t=tables; b=$t/base; lean=$LEAN_SYSROOT/bin/lean
# The names that the library was made from: another version of Mathlib has others.
roots=0aad476f7afdd4c40228f70df024d6aec56537d0b2483629ac6f1c574545a684
failed() { echo "tables.sh: $1 failed; see $PWD/$2" >&2; exit 1; }
# A step is left out if an earlier run made it with the same programs, from the same files and compiled Lean.
key() {
  { cat $tr $dump; find -L "$here" "$@" -type f -not -path '*/src/*.rs' -print0 | sort -z | xargs -0 cat
    tr : '\n' <<< "$LEAN_PATH" | tail -n +2 | while read -r d; do [ ! -d "$d" ] || find -L "$d" -name '*.olean' -printf '%P %s %T@\n' | sort; done
  } | sha256sum
}
compile() { (cd "$(dirname "$1")" && LEAN_PATH=$OLDPWD/$t/lean:$LEAN_PATH "$lean" -o "$OLDPWD/$t/lean/$(basename "$1" .lean).olean" "$(basename "$1")"); }
dumped() { LEAN_PATH=$PWD/$t/lean:$LEAN_PATH $dump "$@"; }

# Mathlib, and the files of Lean's core and Batteries that hold plain mathematics.
library() {
  local from=(Mathlib Init.{Prelude,Core,SimpLemmas,PropLemmas,Classical,ByCases,WF,Ext}
    Init.Data.{Nat,Int,List,Fin,Option,Function,Ord,Order,Prod,Sum,Bool,Subtype,Rat,Zero,NeZero,Cast,ULift,PLift,BEq}
    Batteries.{Logic,Data.List,Data.Nat,Data.Fin,Data.Int,Data.Rat,Classes})
  local but=(Linear Internal Simproc Control ControlImpl Impl ToString Repr Monadic ToArray ToArrayImpl UInt SInt BitVec String Array Vector Package Cooper OfNat)
  dumped /dev/null -i Mathlib -i Batteries $(printf -- '-p %s ' "${from[@]}") $(printf -- '-x %s ' "${but[@]}") -k Mathlib -k Init -k Batteries -t 1 -l $t/roots.txt
  # Nothing uses these, and the recursor of Acc.below has no translation.
  sed -i '/^Acc\.\(below\|brecOn\)/d' $t/roots.txt
  dumped $t/library.dump -i Mathlib -i Batteries -f $t/roots.txt
}
solvers() { local m; for m in $(cat $b/solve/ORDER); do compile $b/solve/$m.lean; done; dumped $t/solvers.dump $(printf -- '-m %s ' $(cat $b/solve/ORDER)); }
defaults() { cp "$here/lean/TrDefaults.lean" $t; compile $t/TrDefaults.lean; dumped $t/defaults.dump -m TrDefaults; }
# A file with all that it uses, and a file alone.
whole() { compile $1; dumped $t/$(basename $1 .lean).dump -a $(basename $1 .lean); }
alone() { compile $1 > $3; dumped $2/$(basename $1 .lean).dump -a $(basename $1 .lean) -o 1; }
