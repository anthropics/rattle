





      else line = line " " antt_type(words[j]) " →"
      if (words[j] ~ /:$/) { line = line " (" substr(words[j], 1, length(words[j]) - 1) " : " antt_type(words[j + 1]) ") →"; j++ }
    for (j = 2; j <= n; j++) {
    if (kind[name] == "struct") { print "  pub", words[1], ":", antt_type(words[2]); continue }
    line = "  " words[1] " :"
    n = split(fields[i], words, " ")
    print line, named[name]
    }
  # A type of the crate's root that shares its name with a variant gets a suffix.
  # Another crate's type that shares its name with a variant is imported under this one.
  body[name] = body[name] held "\n"; held = ""
  count = split(body[name], fields, "\n")
  emitted[name] = 1
  for (i = 1; i < count; i++) {
  for (i = 1; i <= total; i++) emit(order[i])
  for (i = 1; i <= total; i++) if (named[order[i]] in variant) named[order[i]] = named[order[i]] "-Type"
  for (j = 1; j <= n; j++) if (words[j] in uses && uses[words[j]] ~ (" " name " ")) emit(words[j])
  for (j = 2; j <= n; j++) { word = words[j]; gsub(/Vec<|>/, "", word); uses_of[name, word] = 1 }
  for (pair in uses_of) { split(pair, both, SUBSEP); if (both[2] in kind) uses[both[2]] = uses[both[2]] " " both[1] " " }
  gsub(/[(){},]|= [0-9]+/, " ", held)
  if (head[1] !~ wanted) next
  if (head[2] != "") parameter[name] = " (" head[2] " : Type 0)"
  if (it == "bool") return "Bool"
  if (it ~ /^i[0-9]/) return "ℤ"
  if (it ~ /^u([0-9]|size)/ || it == "ItemId") return "ℕ"
  if (kind[name] == "enum") variant[words[1]] = 1
  if (kind[name] == "struct") sub(/:/, "", held)
  if (match(it, /^Vec<.*>$/)) return "List " antt_type(substr(it, 5, length(it) - 5))
  if (name in emitted) return
  n = split(body[name], words, /[^A-Za-z0-9_]+/)
  n = split(held, words, " ")
  name = head[1]; order[++total] = name; kind[name] = $1; named[name] = prefix name
  next
  print "\npub", kind[name] == "enum" ? "data" : "record", named[name] parameter[name], ": Type 0 where"
  return it in named ? named[it] : it in variant ? "the-" it : it
  split($2, head, /[<>]/)
  }
!name || /^ *(#|$)/ { next }
# A variant may take several lines.
# comes before each file, and says which of its types are wanted.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Writes enums and structs as antt's types, each after those that it uses. A line "#file PREFIX. NAMES"
/^#file / { prefix = substr($2, 1, length($2) - 1); wanted = "^(" $3 ")$"; next }
/^(enum|struct) / {
/^}/ { name = "" }
END {
function antt_type(it,    inner) {
function emit(name,    count, fields, i, words, n, j, line, used) {
kind[name] == "enum" && held ~ /{[^}]*$/ { next }
{
{ held = held " " $0 }
{ sub(/ *\/\/.*/, ""); gsub(/pub(\(crate\))? /, "") }
}
}
}
}
}
