

# Copyright 2026 Anthropic PBC
# Prints a crate whose one constant is the standard input, which has no quotes or backslashes.
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
cat
echo '";'
echo '#![dialect(Rust)]'
printf 'pub const HASHES: &str = "'
