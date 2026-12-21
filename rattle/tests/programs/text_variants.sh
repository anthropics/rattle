














        'refl (it.format!width.ensures.value ∙ it.format!new.ensures.value.0)'
    edit $source '"#{}"' '"#{:4}"'
    edit $source '"#{}"' '"#{:x}"'
    edit $source '"#{}", n' '"#{n}"'
    edit $source '"né".trim()' 'unsafe { std::str::from_utf8_unchecked("né".as_bytes()) }'
    edit $source '"né".trim()' 'unsafe { std::str::from_utf8_unchecked(b"\xff") }'
    edit $source 'char>) -> bool {' 'char>) -> bool ensures { result ≡ false } {'
    edit $source 'char>) -> bool {' 'char>) -> bool ensures { ⊤ } {'
    edit $source 'fn again(n: u32)' 'fn again(n: u16)'
    edit $source 'fn again(n: u32)' 'fn again(n: u64)'
    edit $source 'String) -> bool {' 'String) -> bool ensures { line.new ≡ line.old } {'
    edit $source 'String) -> bool {' 'String) -> bool ensures { ⊤ } {'
    edit $source 'Write) -> bool {' 'Write) -> bool ensures { result ≡ true } {'
    edit $source 'Write) -> bool {' 'Write) -> bool requires { dyn-Write.failed out.old ≡ Some false } {'
    edit text/proofs/Lib.antt 'refl it.format!new.ensures.value.0' \
    edit text/proofs/Lib.antt 'std.Path use refl' 'std.Path use refl, ◌∙◌'
    fails text "naming a dyn writer's members" dyn-Write
    fails text 'claiming that a dyn iterator has an item' is_spent returns
    fails text 'claiming that a dyn writer keeps its text' exclaim_in returns
    fails text 'claiming that a dyn writer succeeds' exclaim returns
    fails text 'claiming the digits of a hex number' 'format!display'
    fails text 'claiming the digits of a padded number' is_plain
    fails text 'making text from other bytes' from_utf8_unchecked-requires
    fails text 'parsing at a smaller type' it.ranges.n
    local source=text/src/main.rt
    proves text "making text from a text's bytes"
    proves text 'claiming nothing of a dyn iterator'
    proves text 'claiming nothing of a text behind a dyn writer'
    proves text 'naming the argument in its hole'
    proves text 'parsing at a larger type'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The cases of variants.sh that are about text.
check_text() {
}
