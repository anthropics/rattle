# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Reads the README, the cases and then the compiler's errors, and prints each difference.

function fail(text) {
  print text
  failed = 1
}

function end_error() {
  if (!error) return
  if (owner && words[owner] && index(error, words[owner])) refused[owner] = 1
  else fail("unexpected " error)
  error = owner = ""
}

FNR == 1 {
  end_error()
  current = ""
}

FILENAME ~ /\.md$/ {
  if (/^## /) in_list = /What is unsupported/
  if (in_list && sub(/^- /, "")) {
    sub(/\. .*/, ".")
    listed[$0] = 0
  }
  next
}

# A case lasts until the next one.
FILENAME ~ /\.rt$/ {
