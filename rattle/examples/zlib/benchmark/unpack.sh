




      '*'/bin/{clang,clang-23,lld,ld.lld,llvm-profdata} '*'/lib/clang ;;
    *) cp "$file" "$folder" ;;
    *.crate | *.tar.* | *.tgz | *.whl | *.zip) bsdtar -xof "$file" -C "$folder" ;;
    *.deb) bsdtar -xOf "$file" 'data.tar.*' | bsdtar -xof - -C "$folder" ;;
    */LLVM-*) bsdtar -xof "$file" -C tools --strip-components 1 \
  --root-prefix "$PWD/sources/packages" --prefix "$PWD/tools" --file sources/packages.txt
  -fuse-ld=lld -Qunused-arguments > tools/bin/clang.cfg
  [ "files:$files" = "$hash  -" ] || { echo "$file has the wrong files" >&2; exit 1; }
  [[ $hash == files:* ]] || continue
  case $file in
  echo "$hash  downloads/${url##*/}"
  esac
  file=downloads/${url##*/} folder=sources/$name
  files=$(cd "$folder"/*/ 2> /dev/null || cd "$folder"; find ! -type d -exec sha256sum {} + | LC_ALL=C sort | sha256sum)
  mkdir -p "$folder"
# Checks each download, installs the tools in tools, and unpacks the rest in sources.
# Clang takes GCC's headers and libraries, not the machine's.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
(cd sources/nasm/* && ./configure --quiet CC=gcc && make --silent --jobs 8 nasm)
done
done | sha256sum --check --quiet
echo --sysroot="$PWD/tools/x86_64-conda-linux-gnu/sysroot" --gcc-install-dir=$(echo "$PWD"/tools/lib/gcc/*/*) \
here=$(dirname "$(realpath "$0")")
HOME=$PWD/sources sources/bin/micromamba create --no-rc --no-env --offline --yes --quiet \
install sources/nasm/*/nasm tools/bin
ln -s "$PWD"/sources/{bun/package/bin/bun,lean/*/bin/{lake,lean},rustc/*/rustc/bin/rustc} tools/bin
mkdir sources
rm -rf tools sources
set -euo pipefail
sources | grep -v '\.conda$' | while read -r hash name url; do
sources | grep -v ^files: | while read -r hash name url; do
sources() { grep https:// "$here/sources.txt"; }
tar -xjf $(sources | sed -n 's|.* micromamba .*/|downloads/|p') -C sources bin/micromamba
{ echo @EXPLICIT; sources | sed -n "s|.* conda .*/|file://$PWD/downloads/|p"; } > sources/packages.txt
