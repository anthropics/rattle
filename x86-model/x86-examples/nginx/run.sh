


  -keyout work/out/key.pem -out work/out/cert.pem
  -subj /CN=localhost -addext subjectAltName=DNS:localhost \
  [ "$1" != serve ] || echo "Serving $url until Ctrl-C."
  [ "$1" = serve ] || trap 'kill "$(cat work/out/pid)"' EXIT
  curl -q -sS --connect-timeout 3600 --noproxy '*' --compressed --cacert work/out/cert.pem $url | expect
  until [ -s work/out/pid ]; do kill -0 $$ 2> /dev/null; sleep 1; done
# ./run.sh serve keeps the server running until Ctrl-C.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Started by root, nginx would look for the user nobody.
# Waits for the server, fetches the page and, unless serving, stops the server.
#!/bin/sh
. ../common.sh
[ "$(id -u)" = 0 ] && user='user root;' || user=
cd "$(dirname "$0")" || exit
client "${1:-}" &
client() {
echo "Making a key and a certificate."
echo "Starting nginx."
environment=OPENSSL_CONF=/dev/null
options=--net
prepare
run "$root/usr/bin/openssl" req -x509 -newkey ec -pkeyopt group:P-256 -noenc \
run "$root/usr/sbin/nginx" -p "$here" -c nginx.conf -g "$user"
url=https://localhost:8443/
wait $!
}
