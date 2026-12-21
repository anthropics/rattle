

    "theorem a") extension=theorem ;;
    *) exec RATTLE "$@" ;;
    exec RATTLE "$@"
# Copyright 2026 Anthropic PBC
# If b or c needed a's theorem, this would time out and fail the build.
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
case "$1 $3" in
crates=$(echo "$@" | sed 's|.*--output \([^ ]*\)/a/a\..*|\1|')
esac
timeout 120 sh -c "until [ -f $crates/b/b.$extension ] && [ -f $crates/c/c.$extension ]; do sleep 0.1; done" &&
