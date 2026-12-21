














    $RATTLE ${step%:*} --crate-name "$2" --library-crates "$2" --output "$1/$2.${step#*:}" "${@:3}"
    $RATTLE link --unproved --crate-name harness --output "$1.$2.unproved" {core,os,access,heap,global,alloc,std,"$1",harness}.rto
    bash "$here/../../bazel/run_tests.sh" "$1".{plain,with_io}.unproved "$1.tests" 2 > "$1.txt"
    harness "$1" plain &&
    harness "$1" with_io &&
    library . "$1" "$2" --tests "${below[@]}" &&
  $RATTLE object --baseline --crate-name harness --output harness.rto "${below[@]}" "${tested[@]}" "$here/../../bazel/harness/$2.rt" &&
  $RATTLE test-list --crate-name "$1" --output "$1.tests" "${below[@]}" "$2"
  diff -r written $version
  done
  for step in interface:rti codegen-interface:rtc mir:rtm 'object --baseline:rto'; do
  if cmp -s "$here/stack/src/lib.rt" $version.rt; then exit 1; fi
  library $version stack $version.rt "${below[@]}"
  library . $crate "$here/../../library/$crate/src/lib.rt" "${lower[@]}"
  local tested=(--interface "$1.rti" --codegen-interface "$1.rtc")
  lower+=(--interface $crate.rti --codegen-interface $crate.rtc)
  mkdir -p "$1"
  test_list "$1" "$2" &&
# Copyright 2026 Anthropic PBC
# harness CRATE ROOT
# library FOLDER NAME ROOT [OPTION]..: writes everything that a library ships.
# SPDX-License-Identifier: Apache-2.0
# Tests the test runner, in the folder that it is given. It runs unproved programs, so it needs a sandbox.
# The library is the same with its tests deleted, and with one edited.
#!/bin/bash
: > none.tests
awk -v RS= -v ORS='\n\n' '!/^ *#\[(test|cfg)/' "$here/stack/src/lib.rt" > deleted.rt
below=(--interface core.rti --codegen-interface core.rtc --interface std.rti --codegen-interface std.rtc)
cd "$1"
cp "$here/captures.rt" .
diff "$here/captures.stderr" captures.stderr
diff "$here/endings/report.txt" endings.txt
diff "$here/expectations/report.txt" expectations.txt
diff "$here/stack/report.txt" stack.txt
done
done
echo "the test runner works"
for crate in core os access heap global alloc std; do
for version in deleted edited; do
harness() {
here=$(realpath -s "$(dirname "$0")")
if bash "$here/../../bazel/run_tests.sh" stack.{plain,with_io}.unproved none.tests > none.txt; then exit 1; fi
if run_tests endings "$here/endings/src/main.rt"; then exit 1; fi
if run_tests expectations "$here/expectations/src/lib.rs" 2> expectations.stderr; then exit 1; fi
if test_list captures captures.rt 2> captures.stderr; then exit 1; fi
library written stack "$here/stack/src/lib.rt" "${below[@]}"
library() {
lower=()
mkdir -p "$1"
RATTLE=$(realpath -s "$RATTLE")
run_tests headers "$here/headers/src/lib.rt"
run_tests stack "$here/stack/src/lib.rt"
run_tests() {
sed 's/check(left == 2/check(|| undefined);\n&/' "$here/stack/src/lib.rt" > edited.rt
sed -n 's|^panicked at .*/src/||p' expectations.stderr | diff "$here/expectations/locations.txt" -
set -eu
test_list() {
}
}
}
}
