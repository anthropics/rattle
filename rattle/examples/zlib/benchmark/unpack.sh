#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks each download, installs the tools in tools, and unpacks the rest in sources.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
sources() { grep https:// "$here/sources.txt"; }

sources | grep -v ^files: | while read -r hash name url; do
  echo "$hash  downloads/${url##*/}"
done | sha256sum --check --quiet

rm -rf tools sources
mkdir sources
tar -xjf $(sources | sed -n 's|.* micromamba .*/|downloads/|p') -C sources bin/micromamba
{ echo @EXPLICIT; sources | sed -n "s|.* conda .*/|file://$PWD/downloads/|p"; } > sources/packages.txt
HOME=$PWD/sources sources/bin/micromamba create --no-rc --no-env --offline --yes --quiet \
  --root-prefix "$PWD/sources/packages" --prefix "$PWD/tools" --file sources/packages.txt

sources | grep -v '\.conda$' | while read -r hash name url; do
