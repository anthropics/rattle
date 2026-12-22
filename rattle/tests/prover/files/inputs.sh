



















    --codegen-interface "$work/lib.codegen-interface" --contracts "$work/lib.contracts" "$@"
    echo "NOT REFUSED $1"
    echo "OTHER ERROR $1: $(head -n 2 "$work/errors")"
    failed=1
    failed=1
  "$work/app.verdict" || status=$?
  'trait Status { fn status() -> u8; } impl Status for lib::It { fn status() -> u8 { 1 } }
  [[ $status == 2 ]]
  echo "#[lang = \"prelude\"] pub mod prelude {} $1" > "$work/lib.rt"
  echo "$3" > "$work/app.rt"
  elif ! grep -qE -- "$2" "$work/errors"; then
  fi
  fn main() -> u8 { lib::It::status() }'
  for_lib=${option/CRATE/lib} for_app=${option/CRATE/app}
  if ! fails "${@:3}"; then
  library "$1"
  library "$2"
  local status=0
  make_interfaces
  make_interfaces
  prove_app
  prove_app
  prove_app $for_lib
  prove_lib
  prove_lib $for_lib
  proving_step contracts lib "$work/lib.rt" "$@"
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" \
  proving_step theorem lib "$work/lib.rt" --contracts "$work/lib.contracts" "$@"
  proving_step verdict app "$work"/{lib,app}.theorem "$@"
  refused "a step above $for_lib" 'made with another .* for .lib.' prove_app
  refused "a verdict with $for_app" 'made with another .* for .app.' verdict $for_lib $for_app
  refused "an old interface of: $2" 'read an interface of .lib.' verdict
  refused "the same, turned" 'read an interface of .lib.' proving_step verdict app "$work"/{app,lib}.theorem
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
  step codegen-interface lib "$work/lib.rt" "$@"
  step interface lib "$work/lib.rt" "$@"
  verdict
  verdict $for_lib
# A build that keeps the library current is trusted for both.
# A new method takes the call from the trait's.
# An edit to an ordinary body leaves the interfaces and the app's theorem current.
# Copyright 2026 Anthropic PBC
# Each of these takes more options.
# edit BEFORE AFTER APP, where the app exits with 2 over the edited library.
# Only the codegen interface has this body.
# read an old interface.
# refused CASE MESSAGE COMMAND...
# Run by hand, a step refuses a proof that was made with other options, and a verdict refuses one that
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
done
echo 'fn main() -> u8 { lib::status() }' > "$work/app.rt"
edit "$item" "$item impl It { pub fn status() -> u8 { 2 } }" \
edit "$item" "${item/1/2}" 'const STATUS: u8 = lib::status(); fn main() -> u8 { STATUS }'
edit "$item" "${item/1/2}" 'fn main() -> u8 { lib::STATUS }'
edit "$item" "${item/1/2}" 'fn main() -> u8 { lib::status!() }'
edit() {
exit $failed
failed=0
for option in '--feature CRATE/fast' '--env CRATE/MODE=fast' '--no-debug-assertions CRATE' '--edition CRATE/2021'; do
item='#[macro_export] macro_rules! status { () => { 1 }; }'
item='pub const fn status() -> u8 { 1 }'
item='pub const STATUS: u8 = 1;'
item='pub struct It;'
library 'pub fn status() -> u8 { 1 }'
library 'pub fn status() -> u8 { let status = 2; status }'
library() {
library=lib
make_interfaces
make_interfaces() {
prove_app
prove_app
prove_app --env lib/B=2 --env lib/A=1 --feature lib/b --feature lib/a
prove_app() {
prove_lib
prove_lib
prove_lib --feature lib/a --feature lib/b --env lib/A=1 --env lib/B=2
prove_lib --feature lib/fast --untracked
prove_lib() {
proving_step() {
refused 'another value' 'made with another' prove_app --feature lib/a --feature lib/b --env lib/A=1 --env lib/B=3
refused() {
source "$(dirname "$0")/../steps.sh"
step logic lib "${logic[@]}"
verdict
verdict
verdict() {
}
}
}
}
}
}
}
}
