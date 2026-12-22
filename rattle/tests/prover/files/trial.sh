












    --interface "$work/high.interface" --contracts "$work/high.contracts" "$@"
    --interface "$work/low.interface" --contracts "$work/low.contracts" \
    below+=(--contracts "$work/$name.contracts")
    cat "$work/errors"
    echo "expected an error with: $1"
    exit 1
    source+=(--interface "$work/$name.interface")
  "$RATTLE" "$1" --crate-name "$2" --library-crates low --threads 8 --output "$work/$2.$1" "${@:3}"
  [[ ! -e $work/app.theorem ]] || { echo "a theorem stayed after: $options"; exit 1; }
  cmp "$work/errors" "$work/expected"
  done
  echo "$2" > "$work/$1.rt"
  fi
  for name in "${@:3}"; do
  if "${@:2}" 2> "$work/errors" || ! grep -q -- "$1" "$work/errors"; then
  local source=("$work/$1.rt") below=() name
  logic+=(--logic "$1=$2")
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" \
  refused 'goal returns' theorem --trial $options
  shift 2
  step "$@" "${logic[@]}" --checked-logic "$work/low.logic" --untracked
  step interface "$1" "${source[@]}"
  theorem
  theorem --trial $options
# A trial keeps what a file names, and what the selected functions lead to. Only a trial drops the rest.
# A trial reports what the theorem step does of the chosen functions, and leaves nothing that a verdict could take.
# Copyright 2026 Anthropic PBC
# refused MESSAGE COMMAND...
# share CRATE SOURCE DEPENDENCY...
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# Unless it is told to leave them, a trial also proves what the chosen functions call.
#!/bin/bash
cmp "$work/errors" "$work/expected"
done
done
done
echo 'fn helper() -> u8 ensures { result ≡ 8 } { 7 } fn main() -> u8 { helper() } fn other() {}' > "$work/app.rt"
echo 'fn helper() -> u8 ensures { result ≡ unknown } { 7 } fn main() -> u8 { helper() } fn other() {}' > "$work/app.rt"
echo 'fn main() -> u8 ensures { result ≡ 7 } { high::status() } fn other() {}' > "$work/app.rt"
echo 'fn main() -> u8 ensures { result ≡ 8 } { high::status() } fn other() {}' > "$work/app.rt"
echo 'fn main() -> u8 { 7 } fn other() {}' > "$work/app.rt"
echo 'from Rattle.app.crate.src use other' >> "$work/Lib.antt"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
for options in '' '--only main' "$records" "$records --only main"; do
for options in '' '--only main' "$records" "$records --only main"; do
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
mv "$work/errors" "$work/expected"
mv "$work/errors" "$work/expected"
proving_step() {
records=$(printf -- '--records %s ' "$work"/{low,middle,high}.contracts.records)
refused 'goal returns' theorem
refused 'goal returns' theorem --trial --only helper --no-callees
refused 'goal returns' theorem --trial --only main
refused 'needs `--contracts`' proving_step theorem low "$work/low.rt" --trial $records
refused 'needs `--trial` and `--only`' theorem --only main --no-callees
refused 'needs `--trial` and `--only`' theorem --trial --no-callees
refused 'needs `--trial`' theorem $records
refused 'one build' theorem --trial --records "$work/high.contracts.records"
refused 'takes `--trial`' proving_step contracts app "$work/app.rt" --trial
refused 'unknown' theorem --only main
refused 'unknown' theorem --only other
refused 'unknown' theorem --trial --only main
refused() {
set -euo pipefail
share high 'pub fn status() -> u8 ensures { result ≡ 7 } { middle::seven() }' low middle
share low '#[lang = "prelude"] pub mod prelude {}'
share middle 'pub fn seven() -> u8 ensures { result ≡ 7 } { 7 }' low
share() {
shift
step logic low "${logic[@]}"
step() {
theorem --trial --only main
theorem --trial --only main --no-callees
theorem --trial --only other
theorem() {
while (($#)); do
work=$1
}
}
}
}
}
