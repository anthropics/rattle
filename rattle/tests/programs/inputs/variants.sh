










        if let Some(bytes) = first { text.extend_from_slice(bytes); text.push(10); }'
    edit $source "b'\\n'" "b' '"
    edit $source '    value[0]' '    value[0] = 1; value[0]'
    edit $source '"MODE"' '"MOOD"'
    edit $source 'if value.len()' 'let _none = 0; if value.len()'
    edit $source 'let text = lines' 'let _first = arguments.next_bytes(); let text = lines'
    edit $source 'let text = lines' 'let _none = 0; let text = lines'
    edit $source 'let text = lines(arguments);' 'let first = arguments.next_bytes(); let mut text = lines(arguments);
    edit $source 'print(text.as_slice())' 'let mut fixed = Vec::new(); fixed.push(10); print(fixed.as_slice())'
    fails inputs/echo 'printing a fixed string' '`known.lines-text.result` (expected)'
    fails inputs/echo 'printing the first argument last' '`known.borrow-next_bytes.new` (expected)'
    fails inputs/echo 'printing them on one line' 'do not join `known.borrow-push.new`'
    fails inputs/echo 'skipping an argument' '`known.borrow-next_bytes.new` (expected)'
    fails inputs/variable 'changing the variable' "isn't mutable"
    fails inputs/variable 'reading another variable' '`79 ∷ 68 ∷ []` (found)'
    local source=inputs/echo/src/main.rt
    local source=inputs/variable/src/main.rt
    proves inputs/echo 'an unused variable'
    proves inputs/variable 'an unused variable'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The variants of programs that read their arguments or their environment. ../variants.sh runs these.
check_echo() {
check_variable() {
}
}
