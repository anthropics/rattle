#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# ./run.sh serve keeps the server running until Ctrl-C.
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
environment=OPENSSL_CONF=/dev/null
url=https://localhost:8443/

echo "Making a key and a certificate."
run "$root/usr/bin/openssl" req -x509 -newkey ec -pkeyopt group:P-256 -noenc \
  -subj /CN=localhost -addext subjectAltName=DNS:localhost \
  -keyout work/out/key.pem -out work/out/cert.pem

