












    "$@" -ldl -pthread -o programs/zlib-rs
    "$here"/drivers/{main,$driver}.c $folder/*.a -Wl,-z,now -o programs/$name-$build
    $(features std rust-allocator __internal-api avx512 vpclmulqdq)
    $(features std rust-allocator export-symbols)
    $(features with-alloc simd simd-adler32)
    --extern miniz_oxide=build/crates/libminiz_oxide.rlib
    --sysroot sources/rust-std/*/rust-std-*/ --cap-lints allow -L build/crates --out-dir build/crates
    -DCMAKE_AR=$PWD/tools/bin/gcc-ar -DCMAKE_RANLIB=$PWD/tools/bin/gcc-ranlib \
    -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF "$@"
    -DCMAKE_C_COMPILER=$compiler -DCMAKE_C_FLAGS="$flags" -DCMAKE_C_FLAGS_RELEASE= \
    -L sources/lean/*/lib/lean -Wl,-z,now,--gc-sections,--start-group -lleancpp -lLean -lStd -lInit \
    -lleanrt sources/lean/*/lib/*.a -Wl,--end-group -lm -ldl -lrt -lpthread
  # zlib-ng's decoder can be faster without -flto.
  $compiler $flags $(printf '%s.o ' $files) -o programs/lean-zip-pgo-$compiler \
  $compiler $flags -std=gnu23 -I $folder -I sources/$name/* -I sources/$name/*/include \
  $link -I build/zlib-gcc -I sources/zlib/* "$here/drivers/zlib.c" build/crates/liblibz_rs_sys.a \
  $link build/crates/libminiz_driver.a "$@" -ldl -pthread -o programs/miniz_oxide
  -u__llvm_profile_runtime $(find sources/rust-std -name 'libprofiler*.rlib')
  [ $compiler = gcc ] || return 0
  build=gcc-no-lto flags=${flags/-flto=auto/}
  cmake -S sources/$name/* -B $folder --log-level=ERROR \
  compiler=$1 build=$1
  crate libz_rs_sys 2021 staticlib sources/libz-rs-sys/*/src/lib.rs -Clto --extern zlib_rs \
  crate miniz_driver 2021 staticlib "$here/drivers/miniz_oxide.rs" -Clto \
  crate miniz_oxide 2021 rlib sources/miniz_oxide/*/src/lib.rs --extern simd_adler32 \
  crate simd_adler32 2018 rlib sources/simd-adler32/*/src/lib.rs $(features std)
  crate zlib_rs 2021 rlib sources/zlib-rs/*/src/lib.rs \
  crate_flags+=" -Cllvm-args=-enable-dfa-jump-thread"
  crate_flags="-Copt-level=3 -Ctarget-cpu=native -Ccodegen-units=1 -Cpanic=abort $1"
  export CARGO_PKG_VERSION=0.6.8 CARGO_PKG_VERSION_MAJOR=0
  flags="-O3 -DNDEBUG -march=native -flto=auto $*"
  lean_zip_again
  library isa-l isa-l isal -DISAL_BUILD_{ISAL_SHIM,TESTS,PERF_TESTS}=OFF
  library libdeflate libdeflate libdeflate_static
  library zlib zlib zlibstatic
  library zlib-ng zlib zlib-ng -DZLIB_COMPAT=ON -DBUILD_TESTING=OFF
  library zlib-ng zlib zlib-ng -DZLIB_COMPAT=ON -DBUILD_TESTING=OFF
  link="gcc -O3 -march=native -Wl,-z,now $here/drivers/main.c"
  llvm-profdata merge --output $profile/default.profdata $profile/*.profraw
  local files=$(find -L build/lean-zip/{,zip/,common/}.lake/build/ir build/lean-zip/*/c -name '*.c')
  local flags="$flags=$PWD/$folder/profile"
  local flags="$flags=$PWD/build/lean-zip-$compiler/profile -fwrapv -mno-avx512fp16"
  local name=$1 driver=$2 target=$3 folder=build/$1-$build
  local name=$1 edition=$2 type=$3 file=$4
  make --silent --directory $folder --jobs 8 $target
  rustc --crate-name $name --edition $edition --crate-type $type $file $crate_flags "$@" \
  shift
  shift
  shift 3
  shift 4
  xargs -P 8 -I {} $compiler $flags -I sources/lean/*/include -c {} -o {}.o <<< "$files"
# all COMPILER FLAG.. where the last flag gets the folder of each codec's profile
# Builds the other codecs in build, and puts their drivers in programs.
# Compiles the C that Lake made from lean-zip, and lean-zip's own, and links it with Lean's libraries.
# Copyright 2026 Anthropic PBC
# crate NAME EDITION TYPE FILE [OPTION]..
# crates PROFILE [LINKED].. builds zlib-rs and miniz_oxide
# Lean's header refuses GCC's arithmetic on 16-bit floats.
# lean-zip is first built as it ships, by Lake with Lean's own C compiler.
# library NAME DRIVER TARGET [OPTION]..
# SPDX-License-Identifier: Apache-2.0
# The profiles are of this benchmark, run on parts of Silesia.
#!/bin/bash
$(find sources/llvm-tools -name llvm-profdata) merge --output build/crates/merged build/crates/profile
all clang -fprofile-use
all clang -mllvm -vp-counters-per-site=16 -fprofile-generate
all gcc -fprofile-generate
all gcc -fprofile-partial-training -fprofile-use
all() {
CORPUS=training FILES= REPEATS=1 "$here/measure.js"
cp -r "$here/drivers/lean-zip" build
crate() {
crates -Cprofile-generate=$PWD/build/crates/profile \
crates -Cprofile-use=$PWD/build/crates/merged
crates() {
done
features() { printf -- '--cfg=feature="%s" ' "$@"; }
for profile in build/*-clang/profile; do
here=$(dirname "$(realpath "$0")")
install build/lean-zip/.lake/build/bin/driver programs/lean-zip
lake --dir build/lean-zip --keep-toolchain --quiet --log-level=error build
lean_zip_again() {
library() {
ln -s "$PWD"/sources/lean-zip-common/* build/lean-zip/common
ln -s "$PWD"/sources/lean-zip/* build/lean-zip/zip
mkdir -p build/crates
rm -rf build
set -euo pipefail
}
}
}
}
}
