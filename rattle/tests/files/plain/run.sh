




  [ "$("$program" | paste -sd ' ')" = "a b 4 0 1 2 1" ]
  [ "$(< lines)" = a ]
  rm lines
"${programs[0]}"
"${programs[3]}"
# Copyright 2026 Anthropic PBC
# run.sh FIELDS IN_DIALECT NO_CLAUSES SIGNATURES: they write to their working directory.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
[ "$(cat first second)" = $'one\nhi' ]
[[ -f journal && ! -s journal && $(< other) == line && -f third ]]
cd "$TEST_TMPDIR"
done
for program in "${programs[@]:1:2}"; do
programs=($(realpath "$@"))
set -euo pipefail
