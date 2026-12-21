











      else { if (!((field, at) in higher)) { higher[field, at] = i; break } at = higher[field, at] }
      ids[field, ++total[field]] = id; names[field, total[field]] = short[name]
      if (!sub(/;.*/, "", id)) id = static_id[name]
      if (id !~ /^[0-9]+$/) { print "error: an item has no id" > "/dev/stderr"; exit 1 }
      if (key < padded(ids[field, at])) { if (!((field, at) in lower)) { lower[field, at] = i; break } at = lower[field, at] }
      if (key == padded(ids[field, at])) { names[field, at] = names[field, i]; break }
      name = substr(rest, RSTART, RLENGTH); id = name
      printf "%s ", id > "crates"
      sub(/[^"]*"/, "", name); sub(/"/, "", name)
    all = all "crate" i " ∷ "
    else if (!sub(/^RattleLanguage\.Syntax\./, "M.", name)) sub(/.*\./, "", name)
    for (at = root; ; ) {
    for (rest = fields[field]; match(rest, /([0-9]+; 1 = )?"Quoted[^"]*"/); rest = substr(rest, RSTART + RLENGTH)) {
    gather(code[listed[i]])
    if (!root) { root = i; continue }
    if (name in short) name = short[name]
    index_of(field)
    key = padded(ids[field, i])
    name = parts[i]
    out = out name parts[i + 1]
    print "" > whole
    print "\nabbrev pub crate" i " : CrateCode\ncrate" i " = " surface(code[listed[i]]) > file
    printf "\nabbrev pub %s : Index M.%s\n%s = ", label[field], type[field], label[field] > whole
    record = record label[field] " = " label[field] "; "
    }
    }
  count = split(crates, listed, " ")
  count = split(text, parts, "\"")
  file = "src/Crates.antt"
  for (field = 1; field <= 5; field++)
  for (field = 1; field <= 5; field++) {
  for (i = 1; i <= count; i++) {
  for (i = 1; i <= modules; i++) print "pub mod Mir" i >> "src/Lib.antt"
  for (i = 1; i <= modules; i++) print "use Build.Mir" i > file
  for (i = 1; i <= total[4]; i++) print ids[4, i] > "statics"
  for (i = 2; i < count; i += 2) {
  for (i = total[field]; i > 0; i--) {
  gsub(/ \{0\}|\\nat /, "", text)
  gsub(/\.M\./, ".", out)
  header(file)
  if (!at) { printf "empty" > whole; return }
  if (!modules || size > 200000) { close(file); file = "src/Mir" ++modules ".antt"; header(file); size = 0 }
  if (is_static && match(rest, /[0-9]+/)) static_id[name] = substr(rest, RSTART, RLENGTH)
  is_static = rest ~ /Static"$/
  next
  out = parts[1]
  print "" > "crates"
  print "\nabbrev pub item" items " : " surface(rest) > file
  print "\nabbrev pub value : Indices\nvalue = record { " record "}" > whole
  print "\nabbrev pub value : List CrateCode\nvalue = " all "[]" > file
  print "from " (terms ? terms : "Build.Terms") " use cons, nil\nfrom Prim.Native.Nat use ℕ\nfrom RattleGenerated.Terms use string_of" > file
  print "from RattleGuarantees.Crates use CrateCode" > file
  print "from RattleIeee.Float use binary32, binary64\nfrom RattleIeee.Arithmetic use ties_away, ties_even, toward_negative, toward_positive, toward_zero" > file
  print "from RattleIntegers.Integer use negsuc, pos, ℤ\nuse RattleLanguage.Syntax as M" > file
  print "from RattleMini.Index use Index, Indices, empty, node" > whole
  print "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use none, some" > file
  print "item" items " = " rest > file
  printf " %s (λ _. %s) ", ids[field, at], names[field, at] > whole
  printf "" > "statics"
  printf "(node " > whole
  printf ")" > whole
  rest = surface(rest); size += length(rest)
  return out
  short[name] = "Mir" modules ".item" ++items
  split("TypeDefinition Impl Function Static ThreadLocal", type, " ")
  split("types impls functions statics thread_locals", label, " ")
  split(code, fields, /; (impls|functions|statics|thread_locals) = /)
  whole = "src/Indices.antt"
  with_modules(file)
  with_modules(whole)
  write(field, (field, at) in higher ? higher[field, at] : 0)
  write(field, (field, at) in lower ? lower[field, at] : 0)
  write(field, root)
  }
  }
  }
  }
!/^"Quoted/ { next }
# Copyright 2026 Anthropic PBC
# Each field of a crate's code lists items, which go on the end of that field's list.
# SPDX-License-Identifier: Apache-2.0
# The last check compares the modules with what was proved. So this is trusted only to keep a file's MIR.
# The tree that inserting the items from the last to the first gives.
# Turns a listing of quoted MIR into modules. The variable crates names each crate's code, in order.
$2 == ":" {
END {
function gather(code,    fields, field, count, i, rest, id, name) {
function header(file) {
function index_of(field,    i, at, key, root) {
function padded(id) { return sprintf("x%40s", id) }
function surface(text,    out, parts, count, i, name) {
function with_modules(file,    i) {
function write(field, at) {
name ~ /\.code$/ { if ($2 == "=") code[name] = rest; next }
{
{ name = substr($1, 2, length($1) - 2); rest = substr($0, length($1) + 4) }
}
}
}
}
}
}
}
}
}
