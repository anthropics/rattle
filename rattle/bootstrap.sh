










  compile "$given" build/stage1 compiler/cli/bootstrap
  compile_with_antt build/stage1/bootstrap
  echo "Stage $stage"
  link "$given" build/stage1 bootstrap
  link build/stage$((stage - 1))/rattle build/stage$stage rattle --image $image
  optimize build/stage$((stage - 1))/rattle build/stage$stage -O3 --profile compiler/cli/rattle/profile.txt
#
#
#   Stage 0 is antt, which Cargo builds.
#   Stage 1 is a slow compiler with no prover, which antt builds with the reference and a proved backend.
#   Stage 2 is the whole compiler, which stage 1 builds.
#   Stage 3 is a dev build of the same, which stage 2 builds. It is fast enough to run O3.
#   Stage 4 is the same at O3, which stage 3 builds. A checked-in profile guides it; nothing is measured.
#   Stage 5 is that again, which stage 4 builds. The two have to be equal, byte for byte.
# antt trusts its cache, and two builds that share one overwrite each other's modules.
# Builds the compiler, as build/rattle.
# Copyright 2026 Anthropic PBC
# Given a compiler, as in `./bootstrap.sh build/rattle`, it has that build stage 1, which is much faster.
# SPDX-License-Identifier: Apache-2.0
# That compiler is then trusted, and no stage has a theorem.
# With a compiler given, antt has little to do, so it isn't worth optimizing fully.
#!/bin/bash
[ "$given" ] || rm -f build/rattle
bootstrap/mounts/generate.sh
build_antt ${given:+--config profile.release.lto=false --config profile.release.codegen-units=16}
build_image
cd "$(dirname "$0")"
compile_with_prover build/stage1/bootstrap build/stage2
diff --recursive --brief build/stage4 build/stage5
done
echo "Stage 0"
echo "Stage 1"
echo "Stage 2"
echo "Stage 3"
echo "Stages 4 and 5 are equal. The compiler is build/rattle, and no theorem covers it."
else
export ANTT_CACHE_DIR=$PWD/build/stage1/antt-cache
fi
for stage in 4 5; do
generate_sources
given=${1:+$(realpath "$1")}
if [ "$given" ]; then
install build/stage5/rattle build/rattle
link build/stage1/bootstrap build/stage2 rattle --image $image
link build/stage2/rattle build/stage3 rattle --image $image
mkdir -p build/stage{1..5}
optimize build/stage2/rattle build/stage3
rm -rf build/stage{1..5}
set -euo pipefail
sha256sum build/rattle
source bootstrap/steps.sh
