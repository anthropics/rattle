




















        [ $name = Rattle.$crate ] || printf ',\n    "%s": "../%s"' $name ${name#Rattle.}
        printf ',\n    "%s": "../../../%s"' $name ${library[$name]}
      elif [ "${library[$name]:-}" ]; then
      fi
      if [[ $name = Rattle.* ]]; then
      sed -E 's/\.[A-Z]?$//' | sort -u | while read -r name; do
    ${folder[runtime]}/specs/$module.antt > $src/$module.antt
    ((${!name} >= 0)) || { echo "$2: $name needs over 63 bits" >&2; exit 1; }
    :digits; s/\b((0x)?[0-9a-f]+)_([0-9a-f])/\1\3/; t digits
    [ "$found" ] || break
    [ "${seen[$crate/${parent#specs/}]:-}" ] || echo "$src/$parent.antt pub mod ${path##*/}"
    [[ $value =~ $arithmetic ]] || { echo "$2: can't compute $name" >&2; exit 1; }
    add ${it%%.*} $(tr . ' ' <<< "${it#*.specs}")
    cat ${folder[$crate]}/$file
    constants "$(prefix $file)" ${folder[$crate]}/$file
    done
    echo "#file $(prefix $file). $names"
    echo "$sum  $to"
    found=$(locate $crate $path${path:+/}$part)
    if [ -f $it ] && [[ $it != ${folder[$1]}/lemmas/* || $2 = Lemmas/* ]]; then echo $it; return; fi
    it=${it#Rattle.}
    mkdir -p "${to%/*}"
    model_body "$file" > "$to"
    parent=${path%/*}
    path+=${path:+/}$part file=$found
    path=$parent
    printf '\n  },\n  "native-extensions": ["nat", "char", "string"]\n}\n'
    printf '\nabbrev pub %s : ℕ\n%s = %d\n' "$1$name" "$1$name" "${!name}"
    printf '{\n  "name": "Mounted_%s",\n  "mounts": {\n    "Rattle.%s": "."' $crate $crate
    printf -v "$name" %d $((value))
    s/^(pub )?const ([A-Z0-9_]+): u[a-z0-9]+ = (.*);$/\2 \3/p' "$2")
    to=$1/${file%%/*}/${file#*/*/*/}
    { echo "${to#"$1"/}:"; model_header "$file"; echo; } >> "$1/HEADERS"
    { grep -RhoE '\bRattle\.[a-z0-9_]+\.|\b(Rattle[A-Za-z0-9]+|X86|X86User|std|native|text|reals|mathlib|seplogic)\.[A-Z]' $src || true; } |
  [ "$file" ] && [ -z "${seen[$crate/$path]:-}" ] || return 0
  [ "$kind" != folder ] || folder[$crate]=$path
  [ "$path" = lib.rt ] || tr / - <<< "${path%.rt}-"
  [ "${folder[$crate]:-}" ] || { echo "$crate has no folder in $here/sources" >&2; exit 1; }
  [ -z "${library[$name]:-}" ] || { echo "${file%/*} and ${library[$name]} are both named $name" >&2; exit 1; }
  add ${module%%.*} $(tr . ' ' <<< "${module#*.}")
  constants '' compiler/limits/src/lib.rt > /dev/null
  crate=${module%%/*} path=specs/${module#*/}
  done
  done
  done
  done
  done < <(grep "^$crate constants " $here/sources)
  done < <(sed -En 's/ as [a-z0-9]+//g; s/u32::MAX/((1<<32)-1)/; s/i32::MAX/((1<<31)-1)/; s/i64::MAX/((1<<62)-1+(1<<62))/
  done < compiler/backend/refinement/model/source/model.lock | sha256sum --check --strict --quiet
  done | awk -f $here/types.awk
  find $src -maxdepth 1 -name '*.antt' -printf 'pub mod %f\n' | sed 's/\.antt$//' | sort > $out.new/Lib.antt
  follow $crate "$path" $file
  for it in $(grep -oE '\bRattle\.[a-z0-9_]+\.specs[.A-Za-z0-9]*' $3 | sort -u); do
  for it in $(sed -En 's/^(pub )?mod (\w+)( +--.*)?$/\2/p' $3); do add $1 ${2//\// } $it; done
  for it in $here/stand-ins/$1/specs/$2.antt ${folder[$1]}/specs/$2.antt ${folder[$1]}/lemmas/${2#Lemmas/}.antt; do
  for part in "${@:2}"; do
  grep -sE '^(from|use) ' $here/stand-ins/$crate/types.antt || true
  grep -svE '^(from|use) ' $here/stand-ins/$crate/types.antt || true
  if diff --recursive --brief --no-dereference "$1" "$2" &> /dev/null; then rm -rf "$1"; else rm -rf "$2"; mv "$1" "$2"; fi
  if grep -q "^$crate \(types\|constants\) " $here/sources; then write_types $crate > $src/types.antt; fi
  library[$name]=${file%/*}
  ln -s "$(realpath --relative-to="$(dirname $out/$crate/src/$path)" -m ${seen[$module]})" $src/$path.antt
  local crate=$1 kind file names
  local crate=$1 path= file= found part
  local it
  local it
  local name value arithmetic='^[A-Za-z0-9_ ()<*/+-]+$'
  local path=${1#src/}
  local sum file to
  mkdir -p "$(dirname $src/$path)"
  mkdir -p $src
  mv $out.new/Lib.antt $src/Lib.antt
  name=$(grep -om1 '"name": *"[^"]*' "$file" | sed 's/.*"//')
  printf 'from Prim.Native.Nat use ℕ\nfrom RattleIntegers.Integer use ℤ\nfrom std.Bool use Bool\nfrom std.List use List\n'
  sed 's/Rattle\.assembler\.specs\.Assembler\b/RattleListing.Listing/; s/Rattle\.runtime\.specs\./RattleListing./' \
  seen[$crate/$path]=$file
  src=$out.new/$crate/src
  src=$out.new/$crate/src
  while [[ $path = */* ]]; do
  while read -r _ _ file; do
  while read -r name value; do
  while read -r sum file; do
  {
  { grep "^$crate types " $here/sources || true; } | while read -r _ _ file names; do
  } > $out.new/$crate/antt-project.json
# ---- Modules
# ---- The model of x86, and its table of system calls
# ---- The runtime's routines, as data
# ---- Types and constants
# A module that is only on the way to another just declares it.
# add CRATE NAME...: links the module that this path ends in, and all that it uses.
# constants PREFIX FILE: its unsigned ones. Each stays a variable of the shell, for later ones to use.
# Copyright 2026 Anthropic PBC
# generate.sh: writes build/mounts, which lets plain antt load the crates' specs that the backend and its proof use.
# locate CRATE PATH: the file of a module of specs/, if there is one.
# replace NEW OLD: an unchanged folder stays as it is, since another antt may be reading it.
# SPDX-License-Identifier: Apache-2.0
# The lock's sums leave out the license headers, so those are kept where antt doesn't read them, in HEADERS.
# The prefix of a file's names.
#!/bin/bash
add() {
cd "$(dirname "$0")/../.."
constants() {
declare -A folder library seen
done
done
done
done < $here/sources
done < <(find -L logic compiler antt/lib antt/port -name antt-project.json -not -path '*/tests/*')
done | sort -u | while read -r file line; do echo "$line" >> $file; done
export LC_ALL=C
follow() {
for crate in "${!folder[@]}"; do
for module in "${!seen[@]}"; do
for module in $(grep -v '^#' $here/modules); do
for module in Inputs Launch Routines Vdso; do
here=bootstrap/mounts out=build/mounts
ln -s ../../../../$here/listing/Listing.antt $src
locate() {
mkdir -p $src
mkdir -p build
prefix() {
printf 'pub mod %s\n' Inputs Launch Listing Routines Vdso > $src/Lib.antt
replace $out{.new,}
replace build/call-table{.new,}
replace build/x86-model{.new,}
replace() {
rm -rf build/{x86-model,call-table,mounts}.new
sed 's/Mounted_runtime/RattleListing/; /"Rattle.runtime"/d' $out.new/runtime/antt-project.json > $out.new/listing/antt-project.json
set -euo pipefail
shopt -s inherit_errexit
source bootstrap/steps.sh
src=$out.new/listing/src
while read -r crate kind path; do
while read -r file; do
write_call_table build/call-table.new/src
write_model build/x86-model.new
write_model() {
write_types() {
}
}
}
}
}
}
}
}
