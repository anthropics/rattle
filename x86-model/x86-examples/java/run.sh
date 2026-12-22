


  -XDstringConcat=inline -d work Demo.java)
  -XX:+PrintCompilation -Xlog:gc,deoptimization=debug -cp work Demo | tee work/log
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The package's settings are links into /etc. Point them into work/root/etc.
#!/bin/sh
(NATIVE=1; run "$jre/bin/java" -m jdk.compiler/com.sun.tools.javac.Main \
. ../common.sh
cd "$(dirname "$0")" || exit
echo "Starting Java."
echo "The lines that don't depend on timing:"
find "$jre" -lname '/etc/*' -exec sh -c 'ln -sfn "$0$(readlink "$1")" "$1"' "$root" {} \;
jre=$root/usr/lib/jvm/java-25-openjdk-amd64
options="--seed ${SEED:-1}"
prepare
sed -E 's/.*(level=4 [^ ]*) [^ ]* ([^ ]*) .*/deoptimization: \1 \2/; /^[0-9[]/d' work/log | expect
status run "$jre/bin/java" -XX:+UseG1GC -Xmx8m -Xmn1m -Xss256k -XX:-UsePerfData -Xbatch \
