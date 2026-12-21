# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The variants of programs that read their arguments or their environment. ../variants.sh runs these.

check_echo() {
    local source=inputs/echo/src/main.rt

    edit $source 'let text = lines' 'let _none = 0; let text = lines'
    proves inputs/echo 'an unused variable'

    edit $source 'let text = lines' 'let _first = arguments.next_bytes(); let text = lines'
    fails inputs/echo 'skipping an argument' '`known.borrow-next_bytes.new` (expected)'

    edit $source 'let text = lines(arguments);' 'let first = arguments.next_bytes(); let mut text = lines(arguments);
        if let Some(bytes) = first { text.extend_from_slice(bytes); text.push(10); }'
    fails inputs/echo 'printing the first argument last' '`known.borrow-next_bytes.new` (expected)'

    edit $source 'print(text.as_slice())' 'let mut fixed = Vec::new(); fixed.push(10); print(fixed.as_slice())'
