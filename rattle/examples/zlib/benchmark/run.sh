




    (cd "$here" && bazel build --define=variant=$variant //examples/zlib/benchmark/drivers/rattle:driver)
    install "$here/../../../bazel-bin/examples/zlib/benchmark/drivers/rattle/driver" "$work/programs/rattle-$variant"
    install "$PROGRAMS/rattle-$variant" "$work/programs"
  [ -f "$file" ] || { curl --fail --location --no-progress-meter --retry 3 --output "$file.part" "$url" && mv "$file.part" "$file"; }
  [ -f $name.done ] || step $name
  [ -z "${MIRROR:-}" ] || url=$MIRROR/${url##*/}
  date -u; cat /proc/loadavg; grep MHz /proc/cpuinfo | cut -d : -f 2 | xargs
  echo "CORES=${CORES:-} REPEATS=${REPEATS:-} FILES=${FILES:-} PROGRAMS=${PROGRAMS:-}"
  echo "MIRROR=${MIRROR:-} RUN_UNDER=${RUN_UNDER:-}"
  else
  fi
  file=downloads/${url##*/}
  grep -s . /sys/fs/cgroup/cpu.{max,stat} || :
  grep -s . /sys/kernel/mm/transparent_hugepage/{enabled,defrag} /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor || :
  if [ -n "${PROGRAMS:-}" ]; then
  lscpu; lscpu --extended; head -1 /proc/meminfo; uname -r; getconf GNU_LIBC_VERSION
  sha256sum programs/*; load
  touch $name.done
# Copyright 2026 Anthropic PBC
# run.sh [WORK] fetches, builds and measures everything in the folder WORK. README.md lists the settings.
# SPDX-License-Identifier: Apache-2.0
# The rest needs no network.
#!/bin/bash
[ ! -e "$work" ] || [ -d "$work/downloads" ] || { echo "$work has other files" >&2; exit 1; }
cd "$work"
done
done
done
export PATH=$PWD/tools/bin:$PATH
for name in unpack.sh corpus.js build.sh; do
for variant in lean-zip faster assembly; do
grep -o 'https://.*' "$here/sources.txt" | while read -r url; do
hash awk bzip2 curl find getconf grep gzip lscpu sed tar taskset xargs
here=$(dirname "$(realpath "$0")")
load >> results/machine.txt
load() {
mkdir -p "$work"/{downloads,programs,results}
set -euo pipefail
step measure.js
step report.js
step() { echo "$(date +%T) $1"; ${RUN_UNDER:-} "$here/$1"; }
work=${1:-zlib-benchmark}
{
}
} > results/machine.txt
