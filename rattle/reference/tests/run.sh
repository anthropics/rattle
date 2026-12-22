









      "${programs[i]}" > "cases/case$i.rt"
      install -D -m 644 "$here/helpers/$helper.rt" "cases/case$i/$helper.rt"
    cat "$here/Verdict.antt.in"
    compare "${programs[i]}"
    done
    echo "mod case$i;"
    echo "value = verdict [ $(od -An -v -tu1 "$1" | xargs printf '%s, ')]"
    for helper in $(sed -En 's/^mod (\w+);.*/\1/p' "${programs[i]}"); do
    sed -E "s/^fn main/pub fn main/; s/\\bcrate::/&case$i::/g; s/pub\\(crate\\)/pub(in crate::case$i)/g" \
  "$ANTT" nf --step-limit 10000000000 --memory-limit 256GiB "work/src/$name.antt" value 2> /dev/null | tr -d '"' | compare "$1"
  [ "${found//[[:space:]]}" = "${expected//[[:space:]]}" ] || echo "${1#"$here"/}:" $found", not" $expected
  done
  earlier+=" $crate"
  echo "$crate $here/../../library/$crate/src/lib.rt$earlier"
  echo "pub mod $name" >> work/src/Lib.antt
  echo '_ => 255 } }'
  echo 'fn main() -> u8 { let mut it = [255u8]; let _ = std::io::read(0, &mut it); match it[0] {'
  for i in "${!programs[@]}"; do
  for i in "${!programs[@]}"; do echo "$i => case$i::main(),"; done
  found=$(cat) expected=$(sed -n 's|^//= ||p' "$1")
  local found expected
  local name
  name=Case$(md5sum <<< "$1" | cut -c -16)
  printf "\\x$(printf %02x "$i")" > input
  {
  { status=0; timeout 60 $RUN_UNDER "$PWD/program" < input || status=$?; echo "returns $status"; } |
  } > "work/src/$name.antt"
# Checks each case against its "//=" lines. README.md says how to run this.
# compare CASE: prints a line unless the standard input is what the case expects, but for spaces.
# Copyright 2026 Anthropic PBC
# judge CASE: takes it through the checks that stage 0 skips too.
# SPDX-License-Identifier: Apache-2.0
# Stage 0 skips what it refuses, so a case could pass without the item that it is about.
# The first goes alone, so that the others find what they share in antt's cache.
# The programs are the modules of one crate, whose main reads which of them to run.
#!/bin/bash
: "${RUN_UNDER:?has to be a command that runs an unproved program}"
[ ! -s failures ]
cat failures
cd "$scratch"
compare() {
done > crates
done > failures
earlier=
echo "$(wc -l < failures) of $((${#programs[@]} + ${#verdicts[@]})) cases fail"
echo "cases cases/main.rt os std declared" >> crates
echo "declared $here/helpers/declared/lib.rt std" >> crates
export -f compare judge
export LC_ALL=C ANTT=${ANTT:-antt} here
for crate in core os access heap global alloc std; do
for i in "${!programs[@]}"; do
here=$(dirname "$(realpath "$0")")
judge "${verdicts[0]}" >> failures
judge() {
mkdir cases
printf '%s\n' "${verdicts[@]:1}" | xargs -P "${JOBS:-8}" -I {} bash -c 'judge "$0"' {} >> failures
programs=("$here"/programs/*/*.rt)
scratch=$(mktemp -d)
set -euo pipefail
trap 'rm -r "$scratch"' EXIT
verdicts=("$here"/verdicts/*/*.rt)
WORK=$PWD/work "$here/../stage0/stage0.sh" --unproved crates program
{
{ grep ' cases::' work/skipped || :; } | { grep -v '::unused: ' || :; } >> failures
}
}
} > cases/main.rt
