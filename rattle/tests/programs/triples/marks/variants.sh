




















    edit $conditions/src/main.rt '    One.size();' '    let _endless = Endless;'
    edit $conditions/src/main.rt '    One.size();' '    positive(0);'
    edit $conditions/src/main.rt '#![total]' '#![never_panics]'
    edit $conditions/src/main.rt '(0 < least)' '(0 ≤ least)'
    edit $listed/src/main.rt "$answer" "$answer spec { λ run. partial (λ _. all_but spawns) requires run ensures }"
    edit $listed/src/main.rt "$answer" "$answer spec { λ run. partial (λ _. any_effects) requires run ensures }"
    edit $source $'    number / 2\n}' $'    wait_for(&Stone(0));\n    number / 2\n}'
    edit $source $'    number / 2\n}' $'    while number != 0 {}\n    number / 2\n}'
    edit $source $'no_effects) requires run ensures }\n{\n' $'no_effects) requires run ensures }\n{\n    anything(1);\n'
    edit $source '        weigh(it)' '        wait_for(it); 0'
    edit $source '    weigh(&Stone(1));' '    half(0);'
    edit $source '    weigh(&Stone(1));' '    wait_for(&Stone(1));'
    edit $source '    while it.weight() == 0 {}' '    assert!(it.weight() != 0);'
    edit $source 'is_less { result < number }' 'is_less { result < 100 }'
    edit $source 'let _inside = &self.0;' 'wait_for(&Stone(0));'
    edit $source 'Lift (0 < number)' 'Lift (0 ≤ number)'
    edit $source 'partial (λ _. any_effects)' 'total_if (λ c. bounds-end c) (λ c. panics_only_if (bounds-panic c))'
    fails $conditions "a total caller that meets a spec's cause of panic" positive-allowed
    fails $conditions 'a ghost that lets it run forever' spin-ends
    fails $conditions 'a total function that reaches a partial drop' drop-_endless-ends
    fails $listed 'a spec that would replace its allowance' 'can limit only its panics'
    fails triples/marks "a panic under a spec that has only its bounds' panics" weight-ne0-allowed
    fails triples/marks 'a call that a limit bans' anything-allowed
    fails triples/marks 'a caller that breaks the requires' half-requires
    fails triples/marks 'a condition that lets it run forever' wait_for-ends
    fails triples/marks 'a false ensures' is_less
    fails triples/marks 'a partial call in a total drop' wait_for-ends
    fails triples/marks 'a partial call in a total impl of a generic method' wait_for-ends
    fails triples/marks 'a partial call in a total main' anything-ends
    fails triples/marks 'a partial call under a total spec' wait_for-ends
    fails triples/marks 'a total caller of a partial spec' wait_for-ends
    fails triples/marks 'an endless loop under a total spec' loop-number-smaller
    local conditions=triples/marks/conditions
    local listed=allowing/listed answer='pub fn answer() -> u8'
    local source=triples/marks/src/main.rt
    proves $conditions 'specs in a crate that never panics'
    proves $listed 'a spec that leaves its allowance alone'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The variants of this program, for ../../variants.sh.
check_marks() {
}
