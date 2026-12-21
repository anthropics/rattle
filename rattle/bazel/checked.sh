








    ! grep -q '^[^-d]' <<< "$members" && ! grep -qE '^/|(^|/)\.\.(/|$)' <<< "$names"
    -cf "$entry" -C "$bin" "${results[@]}" -C "$last" key
    mv "$taken/$result" "$bin/$result"
    rm -rf "${bin:?}/$result"
  # An entry ends with its own hash, so one that is cut or renamed shows.
  # The step can write here too.
  # What was unpacked is checked again, before it gets its place.
  [ "$(tar -xOf "$entry" key)" = "$key" ] || { echo "error: $entry is damaged" >&2; exit 1; }
  [ -z "$(find "$taken" ! -type d ! \( -type f -links 1 \))" ] || { echo "error: $entry hides a link or a special file" >&2; exit 1; }
  bash -c "$command" - "$@"
  done
  echo "$key" > "$last/key"
  echo "error: build/checked has no ${results[0]} for this compiler, source and options" >&2
  echo "error: that argument would get another's hash" >&2
  echo "error: that input's path would get another's hash" >&2
  echo "Unpack the release's there, or build with --define checked=off to check it yourself." >&2
  exit 1
  exit 1
  exit 1
  for result in "${results[@]}"; do
  has_only_files || { echo "error: $entry has a link, a special file or a name that leaves its folder" >&2; exit 1; }
  has_only_files || { echo "error: ${results[0]} has a link or a special file" >&2; exit 1; }
  last=$(mktemp -d)
  local members names
  members=$(tar -tvf "$entry") && names=$(tar --absolute-names -tf "$entry") &&
  mkdir "$folder"
  printf '%s\0' "${@//"$bin/"/BIN/}"
  rm -rf "$folder"
  set -- "${@//"external/$repository+"/external/+}"
  set -- "${@//"external/$repository/"/}"
  taken=$(mktemp -d -p "$bin")
  tar --no-same-owner --no-same-permissions -mxf "$entry" -C "$taken" "${results[@]}"
  tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode=u=rwX,go=rX,a-st --hard-dereference \
  trap 'rm -r "$last"' EXIT
  trap 'rm -rf "$taken"' EXIT
#
# Copyright 2026 Anthropic PBC
# FOLDER holds a step's outputs under a hash of the compiler, the arguments and every input. It leaves
# list files. REPOSITORY is Bazel's name for this workspace, which is empty unless another module is the root.
# Only files and folders, with names that stay below the folder that they are unpacked in.
# out the command and the environment, which the rules fix.
# output folder, whose name depends on options that no proof reads.
# Prints each word with its paths as they are when this workspace is the root, and with BIN for Bazel's
# SPDX-License-Identifier: Apache-2.0
# Takes MODE BIN REPOSITORY COMPILER INPUTS OUTPUTS COMMAND FOLDER ARGUMENT.., where INPUTS and OUTPUTS
#!/bin/bash
bin+=${repository:+/external/$repository}
elif [ -f "$entry" ]; then
else
entry=$folder/$key.tar
export LC_ALL=C
fi
fi
fi
has_only_files() {
if [ "$mode" = record ]; then
if printf '%s\n' "$@" | grep -F BIN/ >&2; then
if sed "s|^$bin/||; s/^.//" "$inputs" | grep -F -e "external/$repository/" -e "external/$repository+" >&2; then
key=$({ sha256sum < "$compiler"; portable $# "$@"; portable "${sums[@]}" | sort -z; } | sha256sum)
key=${key%% *}
mapfile -t results < "$outputs"
mapfile -t sums <<< "$sums"
mode=$1 bin=$2 repository=$3 compiler=$4 inputs=$5 outputs=$6 command=$7 folder=$8
portable() {
results=("${results[@]#"$bin/"}")
set -euo pipefail
shift 8
shopt -s inherit_errexit
sums=$(xargs -d '\n' sha256sum -- < "$inputs")
}
}
