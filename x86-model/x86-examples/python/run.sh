#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
usr=work/root/usr
environment="PYTHONPATH=$usr/lib/python3/dist-packages PYTHON_JIT=1
