

# Copyright 2026 Anthropic PBC
# Prints a crate whose one constant is the standard input.
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
echo "pub const HASH: &[u8] = b\"$(cat)\";"
echo '#![dialect(Rust)]'
