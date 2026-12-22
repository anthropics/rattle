









    # The outer redirection hides only the shell's own report of a signal.
    *) echo "status $1" ;;
    *) reason=$(reason_for $status) ;;
    124) echo "timed out" ;;
    132) echo "panicked" ;;
    133) echo "ran out of room" ;;
    50) echo "didn't panic" ;;
    51) echo "returned an error" ;;
    :50) ;;
    [ $status = 52 ] || break
    cat "$errors" >&2
    continue
    echo "FAILED  $name: $reason"
    echo "ignored $name"
    echo "ok      $name"
    failed=$((failed + 1))
    panics:132) has_message "$text" || reason="panicked without the expected message" ;;
    passed=$((passed + 1))
    status=0
    { timeout "${4:-60}" "$executable" "$id" < /dev/null 2> "$errors"; } 2> /dev/null || status=$?
  [[ $message == *"$(sed 's/../ &/g' <<< "$1")"* ]]
  all=" 0a$(hexadecimal < "$errors")"
  case $1 in
  case $expected:$status in
  done
  else
  esac
  esac
  fi
  fi
  for executable in "$harness" "$io_harness"; do
  if [ "$expected" = ignored ]; then
  if [ -z "$reason" ]; then
  local all start message
  message=$(sed -nE "s/.* 0a$start//p; t; s/$start/:/; s/.*://p" <<< "${all% 0a}")
  reason=
  start="$(printf panicked | hexadecimal)( 3a 20|$(printf ' at ' | hexadecimal)( 0[^a]| [^0].)* 3a 0a)"
# "panicked at LOCATION:" that starts a line, or else the first one.
# A harness exits with 50 after a test returns, with 51 if its result is a failure, or with 52 if it lacks the test.
# A panic raises SIGILL, and running out of stack or memory raises SIGTRAP.
# Copyright 2026 Anthropic PBC
# Each byte as a space and two digits, since a variable can't hold every byte.
# run_tests.sh HARNESS IO_HARNESS LIST [SECONDS]: runs each test in a process of its own.
# SPDX-License-Identifier: Apache-2.0
# Whether the panic's message has this hexadecimal text. It follows the last "panicked: " or
#!/bin/bash
[ $failed = 0 ]
[ -s "$3" ] || { echo "there are no tests"; exit 1; }
done < "$3"
echo "$passed passed, $failed failed"
errors=$(mktemp)
harness=$(realpath -e "$1")
has_message() {
hexadecimal() { od -An -v -tx1 | tr -d '\n'; }
io_harness=$(realpath -e "$2")
passed=0 failed=0
reason_for() {
set -eu
trap 'rm "$errors"' EXIT
while read -r id name expected text; do
}
}
