#!/bin/bash
set -euo pipefail
D=../../../bazel-bin/examples/ray_tracer/demo/demo
M=../../../tests/programs/perf/measure
W=${1:-640}
H=${2:-360}
N=${3:-3}
$D save stairs $W $H > stairs$W.scene
$D plain stairs $W $H > rattle$W.ppm
./plain stairs$W.scene > rust$W.ppm
if cmp -s rattle$W.ppm rust$W.ppm; then echo "output: IDENTICAL"; else echo "output: DIFFER"; fi
echo "--- rattle plain ${W}x${H} ---"
for i in $(seq 1 $N); do $M sh -c "exec $D plain stairs $W $H > /dev/null" | tail -1; done
echo "--- rust plain ${W}x${H} ---"
for i in $(seq 1 $N); do $M sh -c "exec ./plain stairs$W.scene > /dev/null" | tail -1; done
