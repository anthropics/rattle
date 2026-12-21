# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Turns a listing of quoted MIR into modules. The variable crates names each crate's code, in order.
# The last check compares the modules with what was proved. So this is trusted only to keep a file's MIR.

function surface(text,    out, parts, count, i, name) {
  gsub(/ \{0\}|\\nat /, "", text)
  count = split(text, parts, "\"")
  out = parts[1]
  for (i = 2; i < count; i += 2) {
    name = parts[i]
    if (name in short) name = short[name]
    else if (!sub(/^RattleLanguage\.Syntax\./, "M.", name)) sub(/.*\./, "", name)
    out = out name parts[i + 1]
  }
  gsub(/\.M\./, ".", out)
  return out
}

function header(file) {
  print "from " (terms ? terms : "Build.Terms") " use cons, nil\nfrom Prim.Native.Nat use ℕ\nfrom RattleGenerated.Terms use string_of" > file
  print "from RattleIeee.Float use binary32, binary64\nfrom RattleIeee.Arithmetic use ties_away, ties_even, toward_negative, toward_positive, toward_zero" > file
  print "from RattleIntegers.Integer use negsuc, pos, ℤ\nuse RattleLanguage.Syntax as M" > file
  print "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use none, some" > file
}

function with_modules(file,    i) {
  header(file)
  for (i = 1; i <= modules; i++) print "use Build.Mir" i > file
}

# Each field of a crate's code lists items, which go on the end of that field's list.
function gather(code,    fields, field, count, i, rest, id, name) {
  split(code, fields, /; (impls|functions|statics|thread_locals) = /)
  for (field = 1; field <= 5; field++)
    for (rest = fields[field]; match(rest, /([0-9]+; 1 = )?"Quoted[^"]*"/); rest = substr(rest, RSTART + RLENGTH)) {
      name = substr(rest, RSTART, RLENGTH); id = name
      sub(/[^"]*"/, "", name); sub(/"/, "", name)
      if (!sub(/;.*/, "", id)) id = static_id[name]
      if (id !~ /^[0-9]+$/) { print "error: an item has no id" > "/dev/stderr"; exit 1 }
      ids[field, ++total[field]] = id; names[field, total[field]] = short[name]
      printf "%s ", id > "crates"
    }
  print "" > "crates"
}

function padded(id) { return sprintf("x%40s", id) }

# The tree that inserting the items from the last to the first gives.
function index_of(field,    i, at, key, root) {
  for (i = total[field]; i > 0; i--) {
    key = padded(ids[field, i])
    if (!root) { root = i; continue }
    for (at = root; ; ) {
      if (key == padded(ids[field, at])) { names[field, at] = names[field, i]; break }
      if (key < padded(ids[field, at])) { if (!((field, at) in lower)) { lower[field, at] = i; break } at = lower[field, at] }
      else { if (!((field, at) in higher)) { higher[field, at] = i; break } at = higher[field, at] }
    }
