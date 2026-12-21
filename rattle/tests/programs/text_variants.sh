# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that are about text.

check_text() {
    local source=text/src/main.rt

    edit $source 'fn again(n: u32)' 'fn again(n: u16)'
    proves text 'parsing at a larger type'

    edit $source 'fn again(n: u32)' 'fn again(n: u64)'
    fails text 'parsing at a smaller type' it.ranges.n

    edit $source '"#{}", n' '"#{n}"'
    proves text 'naming the argument in its hole'

    edit $source '"#{}"' '"#{:4}"'
    edit text/proofs/Lib.antt 'refl it.format!new.ensures.value.0' \
        'refl (it.format!width.ensures.value ∙ it.format!new.ensures.value.0)'
    edit text/proofs/Lib.antt 'std.Path use refl' 'std.Path use refl, ◌∙◌'
    fails text 'claiming the digits of a padded number' is_plain

    edit $source '"#{}"' '"#{:x}"'
    fails text 'claiming the digits of a hex number' 'format!display'
