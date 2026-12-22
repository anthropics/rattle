









    --antt "Lib.antt=$work/Lib.antt" $sliced
    --interface "$work/high.interface" --contracts "$work/high.contracts"
    --interface "$work/lib.interface" --contracts "$work/lib.contracts" \
    below+=(--contracts "$work/$name.contracts")
    cat "$work/errors"
    echo "expected an error with: $1"
    exit 1
    source+=(--interface "$work/$name.interface")
  done
  echo "$2" > "$work/$1.rt"
  echo "use Rattle.high.crate.$library as hidden" > "$work/specs.antt"
  fi
  for name in "${@:3}"; do
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors" || [[ -e $work/app.verdict ]]; then
  local source=("$work/$1.rt") below=() name
  mv "$work/low.theorem" "$work/other.theorem"
  prove high 'pub fn status() -> u8 ensures { result ≡ 7 } { low::status() }' lib low
  prove lib '#[lang = "prelude"] pub mod prelude {}'
  prove low 'pub fn status() -> u8 ensures { result ≡ 7 } { 7 }' lib
  prove low 'pub fn status() -> u8 ensures { result ≡ 8 } { 8 }' lib
  prove_app
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" "$@" \
  proving_step verdict app "$work"/{lib,low,high,app}.theorem
  refused 'not found' prove_app --spec "Lib.antt=$work/specs.antt"
  refused 'one build' proving_step verdict app "$work"/{lib,high,app}.theorem
  refused 'one build' proving_step verdict app "$work"/{lib,other,high,app}.theorem
  refused 'one build' proving_step verdict app "$work"/{low,high,app}.theorem
  refused 'Rattle-low-crate' proving_step verdict app "$work"/{lib,low,other,high,app}.theorem
  refused 'Rattle-low-crate' proving_step verdict app "$work"/{lib,other,low,high,app}.theorem
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  step interface "$1" "${source[@]}"
# A theorem that leaves out `main` gives no verdict, and the error says why.
# A verdict refuses theorems that aren't from one build, and an author can't name what only a theorem shows.
# Copyright 2026 Anthropic PBC
# prove CRATE SOURCE DEPENDENCY...
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
done
done
echo 'fn main() -> u8 ensures { result ≡ 7 } { high::status() }' > "$work/app.rt"
echo 'fn other() {} fn main() -> u8 ensures { result ≡ 8 } { high::status() }' > "$work/app.rt"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
for library in code gathered items link private proofs src; do
for sliced in '' --sliced; do
library=lib
prove() {
prove_app --only other
prove_app() {
proving_step() {
refused 'in `Program`' proving_step verdict app "$work"/{lib,low,high,app}.theorem
refused() {
source "$(dirname "$0")/../steps.sh"
step logic lib "${logic[@]}"
}
}
}
}
