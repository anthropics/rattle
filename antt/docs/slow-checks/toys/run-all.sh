





















      | map("\(.key) \(.value * 100 / ([$s.elaboration, 1] | max) | floor)%") | join(" ")),
     ($s.phases | to_entries | sort_by(-.value) | .[0:3]
     .memory.elaboration_peak_charged_bytes, .memory.kernel_peak_charged_bytes]
    '.declarations[] | select(.name == $n) | .steps.spent[$t][0] | del(.span) | "\($f) \($n) \($t): \(.)"'
    .declarations | map(select(.name != "trans")) | group_by(sizes) | .[]
    cp "src/$toy.antt" "$dir/src/"
    def sizes: .name | sub("^[ws]"; "") | sub("_h[0-9]+$"; "");
    echo "mod $toy" >> "$dir/src/Lib.antt"
    | (.errors[0:1][] | "\($f) \($n): \(.kind): \(.message)"), (.notes[] | "\($f) \($n): note: \(.message)")'
    | [$f, "the sum over \($re)", (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
    | [$f, (.[0] | sizes), (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
    | grep -o '^  body  *[^ ]*' | sed 's/^  body  *toys\.[A-Za-z0-9]*\.//' | paste -s -d ' '
    | jq -r --arg f "$file" '.declarations[] | select(.name | test("line$")) | [$f, .name, .steps.elaboration, .steps.kernel, "reused \(.reused)"] | @tsv'
  "$ANTT" check "${AT[@]}" "src/$1.antt" > /dev/null 2>&1
  "$ANTT" print "$ANTT_CACHE_DIR/records/toys.$1.decls.oantt" | awk -v n="$2" "$RECORD_OF" \
  "$ANTT" report --no-cache --allow-native-ext nat --step-limit "$limit" "$power/src/Lib.antt" | jq -r '.declarations[].errors[0].message'
  : > "$dir/src/Lib.antt"
  [[ $# -eq 0 ]] && set -- "${AT[@]}"
  [[ -f "$kept" ]] || "$ANTT" report --no-cache "$@" "src/$file.antt" > "$kept"
  ANTT_CACHE_DIR="$whole/cache" "$ANTT" report "${AT[@]}" "$whole/src/$file.antt" \
  cat "$kept"
  cp antt-project.json "$dir/"
  done
  echo "$dir"
  echo "run-all.sh: $1 is not an executable file" >&2
  echo "run-all.sh: jq is needed" >&2
  echo "usage: bash run-all.sh PATH-TO-ANTT" >&2
  exit 2
  exit 2
  exit 2
  for toy in "$@"; do
  kept="$TMP/$file$(printf '%s' "$*" | tr -c 'a-zA-Z0-9' '_').json"
  local dir="$TMP/$1" toy
  local file=$1 kept
  local file=$1 name=$2
  local file=$1 name=$2 table=$3
  local file=$1 regex=$2
  mkdir -p "$dir/src"
  printf '%s %s: ' "$1" "$2"
  report "$1" | jq -r --arg f "$1" '
  report "$1" | jq -r --arg f "$1" --arg re "$2" '.declarations | map(select(.name | test($re)))
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg n "$name" '.declarations[] | select(.name == $n)
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg re "$regex" "$ROW"
  report "$file" "$@" | jq -rc --arg f "$file" --arg n "$name" --arg t "$table" \
  shift
  shift
  shift 2
  shift 2
  shift 3
  | @tsv'
  | [$f, .name, ([.status, .errors[0].kind // empty] | join(" ")), $s.elaboration, $s.kernel, $s.largest_task.kernel,
  | jq -r '.declarations[] | select(.name | test("[0-9]$")) | [.name, .steps.elaboration, .steps.kernel, .steps.phases.zonking, .counters.metas_created] | @tsv'
"$ANTT" check --timings -j 1 "$TMP/plain.core.antt" 2> /dev/null | grep 'plain' | cut -f1,2,4-6,8
"$ANTT" nf --no-cache src/E4Shared.antt big 2>&1
"$ANTT" print --standalone --no-cache src/E5OneProdLast.antt plain > "$TMP/plain.core.antt" 2> /dev/null
"$ANTT" report --no-cache "$shared/src/Same.antt" | jq -r --arg f Same --arg re same "$ROW"
#
# A fifth of the default, so that the toys that are meant to be refused end soon.
# A project under TMP that holds the toys named, and whatever the caller adds to its src.
# antt ignores a relative ANTT_CACHE_DIR in favor of the user's own cache, so the directory is made absolute.
# Copyright 2026 Anthropic PBC
# Entry 0's declarations, summed by the sizes in their names.
# for the antt that gave them, so  bash run-all.sh PATH-TO-ANTT | diff RESULTS.txt -  says what has moved since.
# It needs jq, uses no network, and writes only under a temporary directory, which it removes.
# Look 2 of the index: the definitions that were unfolded for NAME.
# Prints the figures and the words that docs/slow-checks.md and its entries quote. RESULTS.txt is that output
# shellcheck disable=SC2016  # $0 is awk's
# shellcheck disable=SC2016  # $re, $f and $s are jq's
# SPDX-License-Identifier: Apache-2.0
# The first error and the notes of one declaration.
# The first row of one table of steps.spent.
# The report of src/FILE.antt under the flags given, or else under AT; each is made once.
# usage: bash run-all.sh PATH-TO-ANTT
#!/usr/bin/env bash
(cd "$shared" && { "$ANTT" nf --shared --no-cache src/E4Shared.antt big > src/Value.antt; } 2>&1)
ANTT=$(realpath -- "$1" 2> /dev/null)
ANTT_CACHE_DIR="$whole/cache" "$ANTT" check "${AT[@]}" "$whole" > /dev/null 2>&1
AT=(--step-limit 10000000)
by_sizes E0Section
by_sizes E0Where
by_sizes() { # FILE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")" || exit 1
done
done
echo "(antt check --timings on the core text of E5OneProdLast's plain: item, kind, steps, interfaces read, bodies read, their names)"
echo "(file, declaration, E, K, from the cache that a check of the whole directory left)"
echo "--- entry 0 (H_V_S, E, K: H helpers, V further variables, S uses of trans in each)"
echo "--- entry 1"
echo "--- entry 2"
echo "--- entry 4"
echo "--- entry 5"
echo "--- entry 7"
echo "--- entry 9"
echo "--- the index, a chain (declaration, E, K, zonking steps, unknowns created)"
echo "--- the index, look 2"
echo "--- the index: what a limit says"
echo "A row: file, declaration, status, E, K, the largest kernel task, the largest phases of E, peak bytes of elaboration and of the kernel."
export ANTT_CACHE_DIR="$TMP/cache"
fi
fi
fi
for file in E5OneBoxLast E5OneProdLast; do rows "$file" '(plain|opens|lemmas?)$'; done
for file in E5UseBoxLast E5UseProdLast; do
for file in E5UseBoxLast E5UseProdLast; do rows "$file" '(line|opens|lemma)$'; done
for file in E7Fuel E7FuelLet E7FuelElim; do rows "$file" '^c[0-9]'; done
for file in E7Function E7Elim E7Let; do rows "$file" '^o[0-9]'; done
for limit in 50000000 50000000000; do
if ! command -v jq > /dev/null; then
if [[ ! -x "$ANTT" ]] || [[ -d "$ANTT" ]]; then
if [[ $# -ne 1 ]]; then
look2 E5OneBoxLast plain
look2 E5OneProdLast plain
look2 E5UseBoxLast long_line
look2() { # FILE NAME
power=$(project power)
printf 'mod Same\nmod Value\n' >> "$shared/src/Lib.antt"
printf 'use Prim.Native.Nat.{ℕ, ◌+◌, ◌^◌}\n\nt : Id ℕ (2 ^ 2000000000) (2 ^ 2000000000 + 0)\nt = refl\n' > "$power/src/Lib.antt"
printf 'use toys.E4Shared.{Tree}\nuse toys.E4Shared\nuse toys.Value\n\nsame : Id Tree E4Shared.big Value.big\nsame = refl\n' > "$shared/src/Same.antt"
project() { # NAME TOY…
RECORD_OF='/^record/ { p = 0; split($0, a, " — "); k = split(a[2], b, ", "); for (i = 1; i <= k; i++) if (b[i] == n) p = 1 } p'
report E0Section | jq -r '.declarations[] | select(.name == "s8_4_8_h2") | "unused by \(.name): \(.block_parameters.unused | join(" "))"'
report ZonkAllOrNothing \
report() { # FILE [antt flags]
ROW='.declarations[] | select(.name | test($re)) | .steps as $s
rows E0Mutual '^(block|lifted12)'
rows E0Shut '^(under|lifted)'
rows E0Where '^w8_4_8$'
rows E1Clause '16$'
rows E1Fun '^(fun|written|go|helper|partly)'
rows E1Slow '^slow(8|16|18)$'
rows E1Written '^(written|ends|partly)16$'
rows E2Clause '^f[0-9]'
rows E2Index '^flip'
rows E2Long '^(by|body|hoisted|nested)'
rows E2Many '^(bare|clauses|named)'
rows E2Recursive '^(sum|seen)'
rows E4Cut '^(split|seg.|half.|whole)$'
rows E4Place '^(as|in)_'
rows E4Whole '^(short|whole)$'
rows E4Whole '^whole$' --step-limit 50000000
rows E5Refused '^same$'
rows E7Field '^first'
rows E7Open '^o24$' --step-limit 50000000
rows E7Open '^o[0-9]'
rows E7Value '^[co][0-9]'
rows E9Tree '^(simp|in_clause|over|by)'
rows E9Tree '^simp17$' --step-limit 50000000
rows() { # FILE REGEX [antt flags]
set -u
shared=$(project shared E4Shared)
spent E9Tree simp12 tactic_calls
spent E9Tree simp17 tactic_calls --step-limit 50000000
spent() { # FILE NAME TABLE [antt flags]
sums E0Mutual '^(g|lifted)'
sums E4Cut .
sums E4Doubling .
sums() { # FILE REGEX
TMP=$(mktemp -d) || exit 1
TMP=$(realpath -- "$TMP")
trap 'rm -rf -- "$TMP"' EXIT
whole=$(project whole E5Base E5Box E5Prod E5UseBoxLast E5UseProdLast)
words E1Fun fun12
words E1Fun fun16
words E2Many bare64 --step-limit 10000
words E2Recursive sum_refused
words E4Whole whole
words E4Whole whole --memory-limit 256MiB
words E5Refused same
words E7Open o24
words E9Tree simp17 --step-limit 50000000
words() { # FILE NAME [antt flags]
}
}
}
}
}
}
}
}
