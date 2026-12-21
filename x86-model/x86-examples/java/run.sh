#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
jre=$root/usr/lib/jvm/java-25-openjdk-amd64

# The package's settings are links into /etc. Point them into work/root/etc.
find "$jre" -lname '/etc/*' -exec sh -c 'ln -sfn "$0$(readlink "$1")" "$1"' "$root" {} \;
