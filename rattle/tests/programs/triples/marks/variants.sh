# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The variants of this program, for ../../variants.sh.

check_marks() {
    local source=triples/marks/src/main.rt

    edit $source $'    number / 2\n}' $'    while number != 0 {}\n    number / 2\n}'
    fails triples/marks 'an endless loop under a total spec' loop-number-smaller

    edit $source $'    number / 2\n}' $'    wait_for(&Stone(0));\n    number / 2\n}'
    fails triples/marks 'a partial call under a total spec' wait_for-ends

    edit $source '    while it.weight() == 0 {}' '    assert!(it.weight() != 0);'
    fails triples/marks "a panic under a spec that has only its bounds' panics" weight-ne0-allowed

    edit $source 'is_less { result < number }' 'is_less { result < 100 }'
    fails triples/marks 'a false ensures' is_less

    edit $source '    weigh(&Stone(1));' '    half(0);'
    fails triples/marks 'a caller that breaks the requires' half-requires

    edit $source $'no_effects) requires run ensures }\n{\n' $'no_effects) requires run ensures }\n{\n    anything(1);\n'
    fails triples/marks 'a call that a limit bans' anything-allowed

    edit $source '    weigh(&Stone(1));' '    wait_for(&Stone(1));'
    fails triples/marks 'a total caller of a partial spec' wait_for-ends

    edit $source 'Lift (0 < number)' 'Lift (0 ≤ number)'
    fails triples/marks 'a condition that lets it run forever' wait_for-ends

