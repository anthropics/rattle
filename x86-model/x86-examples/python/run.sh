

  HOME=work/out LC_ALL=C TZ=UTC0 OPENSSL_CONF=/dev/null"
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# What installing the packages would do.
#!/bin/sh
(NATIVE=1; run $usr/bin/python3.14 -S -m compileall -q -x /tests/ $usr/lib/python3*)
. ../common.sh
cd "$(dirname "$0")" || exit
echo "Starting Python. The first line takes minutes."
environment="PYTHONPATH=$usr/lib/python3/dist-packages PYTHON_JIT=1
ln -sf blas/libblas.so.3 lapack/liblapack.so.3 $usr/lib/x86_64-linux-gnu
prepare
status run $usr/bin/python3.14 -Su tour.py | expect
usr=work/root/usr
