#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# measure.sh SEED COMMAND..  runs each scenario of the stress test, which COMMAND starts.
# It fails on a fault, or if peak RSS passes the scenario's limit. A small leak can stay under that.
# A fifth column limits the address space, in KiB.
seed=$1; shift
peak=$(mktemp); trap 'rm -f $peak' EXIT
status=0
while read -r scenario threads rounds limit space; do
  input="$scenario $seed $threads $rounds"
  output=$(ulimit -v ${space:-unlimited}; /usr/bin/time -f %M -o $peak "$@" <<< "$input") || { echo "$input: failed: $output"; status=1; continue; }
  # Arithmetic can run a command, so it gets only digits.
  [[ $output =~ ^B[[:blank:]]*[0-9]+$ ]] || { echo "$input: bad output"; status=1; continue; }
  rss=$(( $(< $peak) / 1024 ))
  echo "$input: allocated $(( ${output#B} >> 20 )) MiB, peak RSS $rss MiB"
  [ $rss -le $limit ] || { echo "  peak RSS went over $limit MiB"; status=1; }
done <<EOF
0 4 300000 120
1 4 300000 120
2 4 300000 120
3 8 50000 60
