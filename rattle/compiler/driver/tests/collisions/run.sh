








                ((--left >= 0)) || break
                ;;
                case=$rest next=$((${rest%% *} + step))
            *) echo "$word $1 $case $rest" ;;
            built) echo "$(execute "./$rest") $1 $case $rest" ;;
            case $word in
            case)
            end) return ;;
            esac
        ((left < 0)) || echo "stopped $1 $case $(tail -n 1 "errors$2")"
        done
        exec {output}< <(start "$1" "$first" 2> "errors$2")
        exec {output}<&-
        first=$next next= case= left=300
        kill $!
        share $program $job
        start $program 0 > /dev/null &
        started+=($!)
        wait $!
        while read -r -t 600 word rest <&$output; do
    ((status == 0)) || { echo "a job failed" >&2; exit 1; }
    done
    done
    done > results$job 2> /dev/null &
    exec "$test" "$here/../../../../library" "$here/programs" "$1" "$mode" "$2" $step
    exit
    for job in "${started[@]}"; do wait "$job" || status=1; done
    for program in $programs; do
    for program in $programs; do
    grep -q "^[a-z]* $program " results* || { echo "$program had no case" >&2; exit 1; }
    if (($? == 42)); then echo ran; else echo miscompiled; fi
    local job status=0
    local next=$2 first word rest case output left
    rm "$1"
    sha256sum $programs
    started+=($!)
    timeout 10 "$1" < /dev/null > /dev/null
    wait_for_jobs
    while [ -n "$next" ]; do
! grep -hvE '^(ran|same|refused) ' results* && grep -q '^ran ' results*
# Copyright 2026 Anthropic PBC
# run.sh TEST pairs|seeds|outputs. See README.md.
# share PROGRAM FIRST: one job's cases, with a line for each. After a crash or a hang it goes on.
# SPDX-License-Identifier: Apache-2.0
# start PROGRAM FIRST
# The test's memory grows with each case, so it also starts again after every 300.
#!/bin/bash
cut -d ' ' -f 1,2 results* | sort | uniq -c
done
done
execute() {
fi
for ((job = 0; job < jobs; job++)); do
for program in $programs; do
here=$(dirname "$(realpath "$0")") test=$(realpath "$1") mode=$2 jobs=$(nproc)
if [ "$mode" = outputs ]; then
set -u -o pipefail
share() {
start() {
started=()
step=$((jobs * ${EVERY:-1})) programs="runs no_main bad_names bad_impls bad_bodies"
trap 'rm -r "$work"' EXIT
wait_for_jobs
wait_for_jobs() {
work=$(mktemp -d) && cd "$work" || exit
}
}
}
}
