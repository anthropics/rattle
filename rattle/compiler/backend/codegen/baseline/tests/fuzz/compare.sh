







      continue
      rm "$program" "$program.expected" "$program.actual"
    chmod +x "$program"
    fi
    if cmp "$program.expected" "$program.actual"; then
    { timeout 10 $RUNNER "$program"; echo $?; } > "$program.actual"
  echo "seed $seed failed"
  failures=$((failures + 1))
  fi
  if $RUNNER "$fuzzer" "$seed" "$program" "$program.expected" "${5:-0}"; then
  program=$PWD/$seed
#
# A record of the output is two words: the number of the statement that printed it, and the value.
# compare.sh FUZZER FIRST LAST [STEP [GAP]]: runs each seed's executable, and compares it with the interpreter.
# Copyright 2026 Anthropic PBC
# Everything runs under $RUNNER, and needs to write only to the current directory.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
: "${RUNNER:?must be a command that runs its arguments in a sandbox}"
[ "$failures" = 0 ]
done
failures=0
for seed in $(seq "$2" "${4:-1}" "$3"); do
fuzzer=$1
