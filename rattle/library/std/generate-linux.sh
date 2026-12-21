#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Writes src/os/linux.rt and its proofs from the table of signatures. It needs antt on the PATH.
set -euo pipefail
cd "$(dirname "$0")"

signatures=$(realpath ../../logic/linux/signatures) project=$(mktemp -d)
trap 'rm -r "$project"' EXIT
mkdir "$project/src"
sed "s|: \"\.|: \"$signatures/.|; s|RattleLinuxSignatures|Calls|; s|\"mounts\": {|& \"RattleLinuxSignatures\": \"$signatures\",|" \
  "$signatures/antt-project.json" > "$project/antt-project.json"
cat > "$project/src/Lib.antt" << END
from Prim.Native.String use String
from RattleLinuxSignatures.Shapes use Test, shapes
from RattleLinuxSignatures.Signatures use starts, test_of
from RattleSpecs.SystemCalls use CallSignature
from std.List use List, [], map, ◌∷◌
abbrev calls : List (String × CallSignature)
calls = map (λ (it : String × (Test → CallSignature)). (it.0, it.1 (test_of it.0))) shapes
abbrev with_starts : List String
with_starts = map (λ (it : String × _). it.0) starts
END

# One line for each call: its name, its kind, whether it takes any arguments or only some, and its parameters.
calls=$(antt nf --whole "$project/src/Lib.antt" calls | sed 's/("/\n&/g' |
  sed -E '/^$/d; s/(\w+\.)+(\w)/\2/g; s/\[\]\)? \(λ \w+\. true\).*/]any/; s/\[\]\)? \(λ.*/]some/; s/(stops_program|takes_buffers|takes_header|takes_attribute).*/\1 ]any/
    s/\("(\w+)", (\w+) (.*)\](\w+)/\1 \2 \4\n\3/' | while read -r head && read -r rest; do
  echo "$head $(sed -E 's/[()]//g; s/ ∷ ?/,/g; s/ /:/g; s/,/ /g' <<< "$rest")"
done)
with_starts=$(antt nf --whole "$project/src/Lib.antt" with_starts)
has_start() { [[ $with_starts = *\"$call\"* ]]; }

joined() { local all=$(printf "%s$1" "${@:2}"); echo "${all%"$1"}"; }
list() { if (($#)); then echo "[ $(joined ', ' "$@") ]"; else echo '[]'; fi; }
nested() { if (($#)); then echo "($1, $(nested "${@:2}"))"; else echo tt; fi; }
each() { local one; for one in "${@:2}"; do printf "$1\n" "$one"; done; }

# Like list, but an item between question marks is a list itself.
flattened() {
  local all=$(list "$@" | sed -E 's/\?([^?]*)\?/] ++ \1 ++ [/g; s/, \]/ ]/g; s/\[, /[ /g; s/\[ \] \+\+ | \+\+ \[ \]//g')
  if [[ $* = *\?* ]]; then echo "($all)"; else echo "$all"; fi
}

# ---- Each kind of parameter adds to the wrapper's text, and to its proof's steps.

require() { requires+="
    requires $1 { $2 }"; }

add_number() {
  local name=number_$((index + 1))
  inputs+=("$name: $1") operands+=("$name: $1") passed+=("$name") numbers+=("$name")
  models+=("n$index")
  steps+="
    let n$index = nth_number a.models $index
    typed ← typing $index refl
    is ← learn [ \"$index\" ] (scalar_out _ _ _)
    rewriting $index refl ($1_is typed is)"
}

the_lent() { echo "nth_lent (a.ghost.0 $lifetimes) a.models a.values $index"; }

add_slice() {
  local type=$1 start="$name.$3()" slice=$(the_lent)
  case $mode in
  maybe) type="Option<$1>" start="match $name { Some(it) => it.$3(), None => 0 as $2 }" ;;
  some) slice="inside ($slice)" ;;
  empty) slice="or_empty ($slice)" ;;
  esac

  inputs+=("$name: $type") operands+=("$name: $2") passed+=("${name}_start")
  body+="
    let ${name}_start = $start;"
  steps+="
    let s$index = $slice
    let lasts$index = outlives_nth a.ghost.0 $slice_count B.witnesses.during $lifetimes refl lasts"
  lifetimes=$((lifetimes + 1))
}

enter_arm() {
  reads+="
    rewriting $index refl case$index.0
    assigning refl
    switching refl
    assigning refl"
}

name_parts() {
  local parts="let parts$index = slice_is $2 $bytes s$index
      (declared_variants (K.has_types core_types.slice-$1-head.id _ refl) (to_args [ int_type u8 ]) refl) typed is$index"
  if [ "$mode" = some ]; then
    enter_arm
    reads+="
    typed ← typing_latest refl
    $parts
    rewriting_latest refl parts$index.0"
  else
    steps+="
    typed ← typing $index refl
    $parts
    rewriting $index refl parts$index.0"
  fi
}

# read_field CALLEE TYPE
read_field() {
  [ $bytes = sent_bytes ] || reads+=$(printf '\n    assigning refl%.0s' 1 2 3)
  reads+="
    _ ← invoking τ t ($1 G B (has $1_use refl) partly) (as_slice $2 $bytes s$index) [] \"field\" refl
      ⊑_static (passed_on B t _ suits) (calls_down B 1) itself
    is ← obtain \"field\" itself
    rewriting_latest refl is"
}

add_sent() {
  name=$1_$((index + 1)) bytes=sent_bytes
  size="length $name.now" sent+=("$name.now") shared+=($index) roles+=("(sends, s$index)")
  add_slice '&[u8]' '*const u8' as_ptr
  steps+="
    is$index ← learn [ \"$index\" ] (measured s$index)"
  name_parts RefSlice shared_bytes
  read_field the_ptr shared_bytes
}

# add_filled fills|updates
add_filled() {
  name=buffer_$((index + 1)) bytes=old_bytes
  size="length $name.old" buffers+=("($name.old, $name.new)") mutable+=($index) roles+=("($1, s$index)")
  [ $1 = fills ] || sent+=("$name.old")
  add_slice '&mut [u8]' '*mut u8' as_mut_ptr
  steps+="
    update [ \"$index\", \"alive\" ] [ \"$index\" ] (measuring τ s$index lasts$index)
    is$index ← obtain \"$index\" itself
    have [ \"$index\" ] [ \"$index\", \"alive\" ] itself"
  name_parts MutSlice mutable_bytes
  read_field the_mut_ptr mutable_bytes
}

measure() {
  body+="
    let ${name}_size = $name.len();"
  read_field the_len shared_bytes
  arguments+=("$1 (span $bytes s$index).start (span $bytes s$index).size")
}

add_size() {
  measure $1
  operands+=("${name}_size: usize") passed+=("${name}_size") numbers+=("$size")
  models+=("length ($bytes s$index)")
  if [ "$mode" != empty ]; then
    not_empty+=("inl asked.$name") && require $name "0 < $size"
    [ $1 = sending ] || room+=("asked.$name")
    return
  fi

  local parts="(span $bytes s$index).start (span $bytes s$index).size"
  body+="
    let ${name}_start: ${operands[-2]#*: } = crate::io::start_for(${name}_start, ${name}_size);"
  reads+="
    past_copies refl
    _ ← asking (ptr (start_for $parts)) (to_start_for G B τ t suits (has start_use refl) (z.1).1 $parts) refl
    past_copies refl"
  arguments[-1]="$1 (start_for $parts) (span $bytes s$index).size" not_empty+=("may_start $parts")
  [ $1 = sending ] || room+=(tt)
}

# Only these take an empty slice. Given one, getxattr would answer with a size that it didn't fill.
if_empty() { case $call in read | write | pread64 | pwrite64 | sendto | recvfrom*) echo empty ;; esac; }

# add_items ROLE ARGUMENT SIZE BYTES [NULLABLE]: a slice of a fixed size, or of a number of items.
add_items() {
  local nullable=${5:-} count=$4 model=$4 items=0 positive=omega slice
  if [ $3 = previous_u32 ]; then add_number u32 && items=n$index && index=$((index + 1)); fi
  if [ $1 = sends ]; then add_sent bytes; else add_filled $1; fi
  slice=$index
  if [ -n "$nullable" ]; then numbers+=(1) models+=(1); fi
  if [[ $3 = next_* ]]; then index=$((index + 1)) && add_number ${3#next_} && items=n$index; fi

  if [ $3 != fixed_size ]; then
    count="number_$((${items#n} + 1)) * $4" model="$items * $4" positive="omega only asked.${name}_not_empty"
    require ${name}_not_empty "0 < ${count% \* *}"
  fi
  require $name "$size ≡ ${count% \* 1}"
  steps+="
    let size$slice : (span $bytes s$slice).size ≡ $model = omega only asked.$name"
  [ $1 = sends ] || room+=("has_room size$slice ($positive)")
  sizes+=(size$slice) not_empty+=("($positive${nullable:+, parts$slice.1})")

  local argument=${2/START/(span $bytes s$slice).start}
  arguments+=("${argument/ITEMS/$items}")
}

# add_none ARGUMENT SIZE. Its number of items, if it has one, is 0.
add_none() {
  local count= slice
  if [ $2 = previous_u32 ]; then add_number u32 && count=$index models[-1]=0 index=$((index + 1)); fi
  enter_arm
  slice=$index models+=(0) arguments+=("$1") lifetimes=$((lifetimes + 1))
  if [[ $2 = next_* ]]; then index=$((index + 1)) && add_number ${2#next_} && count=$index models[-1]=0; fi

  [ -z "$count" ] || zeros+=" $count " steps+="
    let zero$count = asked.${names[slice]}_not_empty
    rewriting $count refl (is_zero zero$count)"
}

# Rewrites what a slice adds to the clauses, so that it is about an `Option`.
add_option() {
  local earlier=$requires slice=$index flag=${#numbers[@]} sent_before=${#sent[@]} filled_before=${#buffers[@]} count=
  case $1 in
  *:next_*) count=number_$((index + 2)) ;;
  *:previous_*) count=number_$((index + 1)) slice=$((index + 1)) flag=$((flag + 1)) ;;
  esac
  options+=("$slice $([[ $1 = sends* ]] && echo shared || echo mutable) $(index=$slice the_lent)")
  requires=
  mode=maybe add_parameter $1

  local name=${inputs[slice]%%:*}
  requires=$earlier$(sed -E "s/$name\./it./; s/\{ (.*) \}/{ elim $name [ Some it ↦ \1 | None ↦ ⊤ ] }/
    /_not_empty/ { s/Some it/Some _/; s/⊤/$count ≡ 0/ }" <<< "$requires")
  numbers[flag]="specs.linux.flag $name"
  ((sent_before == ${#sent[@]})) || sent[-1]="?specs.linux.if_any $name (λ it. ${sent[-1]//$name/it})?"
  ((filled_before == ${#buffers[@]})) || buffers[-1]="?specs.linux.if_any $name (λ it. ${buffers[-1]//$name/it})?"
}

# add_queued ROLE ARGUMENT TYPE..: a queue's message, and then the numbers after it. The first is its text's size.
add_queued() {
  local slice=$index given= ty text_size=$((index + 1))
  if [ $1 = sends ]; then add_sent message && numbers+=(1) models+=(1); else add_filled fills; fi
  for ty in "${@:3}"; do index=$((index + 1)) && add_number $ty && given+=" n$index"; done

  require ${name}_not_empty "0 < number_$((text_size + 1))"
  require $name "$size ≡ 8 + number_$((text_size + 1))"
  operands+=("${name}_text: *mut u8") passed+=("${name}_text")
  body+="
    let ${name}_text = crate::intrinsics::with_addr(${name}_start, crate::intrinsics::addr(${name}_start) + 8);"

  if [ $1 = sends ]; then
    numbers+=(1) models+=(1) shared=(_type _text) sent_as="(specs.linux.as_parts $name.now)"
    reads+="
    cut ← obtain \"$slice\" (cut_shared s$slice n$text_size asked.$name)
    have [ \"$slice\" ] [ \"_type\", \"_text\", \"_\" ] itself"
  else
    mutable=(_type _text) filled_as="(specs.linux.in_parts $name.old $name.new)" whole=s$slice
    room=("has_room cut.1.type_length omega" "has_room cut.1.text_length asked.${name}_not_empty")
    reads+="
    update [ \"$slice\", \"alive\" ] [ \"$slice\" ] (cut_mutable τ s$slice n$text_size lasts$slice asked.$name)
    cut ← obtain \"$slice\" itself
    have [ \"$slice\" ] [ \"$slice\", \"alike\", \"alive\" ] itself
    have [ \"$slice\" ] [ \"_type\", \"_text\", \"_\" ] itself
    assigning refl
    assigning refl"
  fi
  reads+="
    let lasts_type = lasts$slice
    let lasts_text = lasts$slice
    assigning refl
    computing refl (usize_result _ cut.1.in_space)
    assigning refl"
  roles=("($1, its_type cut.0)" "($1, its_text cut.0)") sizes+=(cut.1.spans)
  arguments+=("$2 (span $bytes s$slice).start$given") not_empty+=("(asked.${name}_not_empty, parts$slice.1)")
}

