









    current = FILENAME ":" FNR
    else fail(at ": this case lacks its error; if it proves, delete it and its limit")
    else fail(current ": the README lacks this limit: " $0)
    if ($0 in listed) listed[$0]++
    if (at in wrong) fail(at ": this case lacks its error, and it must never prove: " wrong[at])
    if (refused[at]) continue
    listed[$0] = 0
    refused[current] = 0
    sub(/\. .*/, ".")
  case_at[FILENAME ":" FNR] = current
  current = ""
  else fail("unexpected " error)
  end_error()
  end_error()
  error = owner = ""
  exit failed
  failed = 1
  for (at in refused) {
  for (limit in listed) if (!listed[limit]) fail("this limit has no case: " limit)
  if (!error) return
  if (/^## /) in_list = /What is unsupported/
  if (in_list && sub(/^- /, "")) {
  if (owner && words[owner] && index(error, words[owner])) refused[owner] = 1
  if (sub(/^\/\/ Error: /, "")) words[current] = $0
  if (sub(/^\/\/ Limit: /, "")) {
  if (sub(/^\/\/ Wrong: /, "")) wrong[current] = $0
  next
  next
  owner = case_at[place]
  place = $2
  print text
  sub(/:[0-9]+$/, "", place)
  }
  }
  }
!owner && $1 == "-->" {
# A case lasts until the next one.
# Copyright 2026 Anthropic PBC
# Reads the README, the cases and then the compiler's errors, and prints each difference.
# SPDX-License-Identifier: Apache-2.0
/^error/ { end_error() }
/^error/ || error { error = error $0 "\n" }
END {
FILENAME ~ /\.md$/ {
FILENAME ~ /\.rt$/ {
FNR == 1 {
function end_error() {
function fail(text) {
}
}
}
}
}
}
}
