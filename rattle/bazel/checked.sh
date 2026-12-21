#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes MODE BIN REPOSITORY COMPILER INPUTS OUTPUTS COMMAND FOLDER ARGUMENT.., where INPUTS and OUTPUTS
# list files. REPOSITORY is Bazel's name for this workspace, which is empty unless another module is the root.
#
# FOLDER holds a step's outputs under a hash of the compiler, the arguments and every input. It leaves
# out the command and the environment, which the rules fix.
set -euo pipefail
shopt -s inherit_errexit
export LC_ALL=C

mode=$1 bin=$2 repository=$3 compiler=$4 inputs=$5 outputs=$6 command=$7 folder=$8
shift 8

# Prints each word with its paths as they are when this workspace is the root, and with BIN for Bazel's
# output folder, whose name depends on options that no proof reads.
portable() {
  set -- "${@//"external/$repository/"/}"
  set -- "${@//"external/$repository+"/external/+}"
  printf '%s\0' "${@//"$bin/"/BIN/}"
}

if sed "s|^$bin/||; s/^.//" "$inputs" | grep -F -e "external/$repository/" -e "external/$repository+" >&2; then
  echo "error: that input's path would get another's hash" >&2
  exit 1
fi

if printf '%s\n' "$@" | grep -F BIN/ >&2; then
  echo "error: that argument would get another's hash" >&2
  exit 1
fi

sums=$(xargs -d '\n' sha256sum -- < "$inputs")
mapfile -t sums <<< "$sums"
key=$({ sha256sum < "$compiler"; portable $# "$@"; portable "${sums[@]}" | sort -z; } | sha256sum)
key=${key%% *}
entry=$folder/$key.tar

