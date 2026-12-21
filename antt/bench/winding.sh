
        ok = ok and d["status"] == "admitted"
        print("N = %s %s: %s, %s kernel steps" % (os.environ["N"], d["name"], d["status"], format(d["steps"]["kernel"], ",")))
      echo "       = $ctor $got ✓"
      echo "       WRONG: $(head -c 80 "$OUT/nf")… ($got sucs)"; exit 1
    # a file with only this direction's definition, so that nf's time is this computation's
    # the numeral prints as pos (suc (… zero))
    /usr/bin/time -f "       nf ${d}N: %es %MKB" "$BIN" nf --no-cache --step-limit $LIMIT "$G" ${d}N > "$OUT/nf"
    else
    fi
    G=$OUT/src/W$N$d.antt
    got=$(grep -o '(suc ' "$OUT/nf" | wc -l || true)
    grep -v -e '-computes' -e '^unfolding' -e "$other" "$F" > "$G"
    if [[ $d == neg ]]; then ctor=negsuc; other=posN; else ctor=pos; other=negN; fi
    if d["name"].endswith("-computes"):
    if head -c 40 "$OUT/nf" | grep -q "^$ctor " && [[ $got -eq $N ]]; then
    t="dbl ($t)"; if [[ ${bits:k:1} == 1 ]]; then t="suc ($t)"; fi
  "$BIN" report --no-cache --step-limit $LIMIT "$F" | N=$N python3 -c '
  # N in unary from its binary digits: n := dbl n, plus one for a set bit
  cat > "$F" <<EOF
  done
  done
  F=$OUT/src/W$N.antt
  for (( k = 0; k < ${#bits}; k++ )); do
  for d in pos neg; do
  t=zero; bits=""; m=$N
  while (( m > 0 )); do bits="$(( m % 2 ))$bits"; m=$(( m / 2 )); done
#
#
#   bench/winding.sh BIN N…        e.g.  bench/winding.sh target/release/antt 100 1000
# and the negative direction — V's coercion from 1 to 0, through the fiber's center — as well.
# Copyright 2026 Anthropic PBC
# For each N: the kernel steps of admitting `refl` at  winding (int_loop (±N)) ≡ ±N  (the conversion
# integers and a real equivalence (suc_equiv, by iso_to_equiv) in place of Bool and an abstract one,
# lib/src/Circle/Winding.antt pins small cases). This is hit-cover.core.antt's measurement with the real
# memory of `antt nf` printing the numeral, whose answer is checked. The program is one module of a
# N-deep composite at S¹, helix of it N V types in a formal composite of types, and winding coerces
# pos zero through all of it to the numeral ±N (lib/src/Circle/LoopSpace.antt says how;
# scratch project that mounts lib/.
# SPDX-License-Identifier: Apache-2.0
# that forces the whole computation; from `antt report`), then /usr/bin/time's wall clock and peak
# Winding numbers of long loops on the circle, through the surface library: int_loop (±N) is an
#!/usr/bin/env bash
'
abbrev dbl : ℕ → ℕ
abbrev n : ℕ
abbrev negN : ℤ
abbrev posN : ℤ
BIN=${1:?usage: winding.sh BIN N…}; shift
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
done
echo '{ "name": "bench", "mounts": { "std": "lib" } }' > "$OUT/antt-project.json"
EOF
for d in json.load(sys.stdin)["declarations"]:
for N in "$@"; do
for N in "$@"; do printf 'mod W%s\nmod W%spos\nmod W%sneg\n' "$N" "$N" "$N"; done > "$OUT/src/Lib.antt"
for N in "$@"; do touch "$OUT/src/W$N.antt" "$OUT/src/W${N}pos.antt" "$OUT/src/W${N}neg.antt"; done
from std.Circle.LoopSpace use int_loop, winding
from std.Int use ℤ, pos, negsuc
from std.Nat use ℕ, zero, suc
from std.Path use ◌≡◌, refl, ◌∙⁻¹◌
HERE=$(cd "$(dirname "$0")" && pwd)
import json, os, sys
LIMIT=1000000000
ln -s "$HERE/../lib" "$OUT/lib"
mkdir "$OUT/src"
n = $t
negN = winding (int_loop (negsuc n))
negN-computes : negN ≡ negsuc n
negN-computes = refl
ok = True
OUT=$(mktemp -d)
posN = winding (int_loop (pos n))
posN-computes : posN ≡ pos n
posN-computes = refl
set -euo pipefail
sys.exit(0 if ok else 1)
trap 'rm -rf "$OUT"' EXIT
unfolding ◌∙⁻¹◌
