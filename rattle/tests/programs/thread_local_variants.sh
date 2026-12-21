# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that are about thread locals.

# add_local TYPE SCALAR declares a thread local of that source type, and describes it as a null of that MIR type.
add_local() {
    local null='Value.ptr (record { address = 0; provenance = no_provenance })'
    edit local/src/main.rt 'static VISITS: Visits;' "static VISITS: Visits; #[thread_local] static OTHER: $1;"
    edit local/proofs/Invariants.antt 'aggregate, to_values' 'aggregate, no_provenance, to_values'
    edit local/proofs/Invariants.antt 'abbrev pub VISITS' "abbrev pub OTHER {𝓁} : ThreadLocalItem {𝓁}
OTHER = record { type = λ _. Scalar Ty.$2; model = nil; value = λ _. $null }

abbrev pub VISITS"
}

check_local() {
    local source=local/src/main.rt described=local/proofs/Invariants.antt

    edit $source 'fn note(visits: &' "fn note<'a>(visits: &'a "
    proves local "naming the borrow's lifetime"

    edit $source 'fn note(visits: &' "fn note(visits: &'static "
    fails local 'borrowing it for longer than its function' 'may not live long enough'

    # A raw pointer gets past the borrow checker, so this one is left to the proof.
    edit $source 'fn note(visits: &' "fn note(visits: &'static "
    edit $source '&VISITS' '&*&raw const VISITS'
    edit local/proofs/Visit.antt '(⊑_meet (⊑_child ⊑_static) ⊑_static)' '⊑_static'
    fails local 'lending it for longer than its thread' Visit.antt

    edit $source 'first_answer ≡ 0' '0 ≡ first_answer'
    edit $source 'visits.now.0 ≡ ' '0 ≡ visits.now.'
    proves local 'turning the first answer around'

    edit $source 'first_answer ≡ 0' 'first_answer ≡ 1'
    edit $described 'u8 (pos 0)' 'u8 (pos 1)'
    edit $described 'number 0' 'number 1'
    fails local 'saying that it starts at 1' VISITS 'type and first value'

    add_local '*const u8' raw_pointer
    proves local 'one that starts as a null pointer'

    add_local '&u8' non_null
    fails local 'one that starts as a null reference' 'may hold only numbers'
}

check_destructors() {
    local merging=destructors/merging initial=destructors/initial

    edit $merging/specs/Lib.antt 'some 0' 'some ((0))'
    proves $merging "another spelling of the mutex's level"

    edit $merging/specs/Lib.antt 'some 0' 'some 1'
    fails $merging 'a destructor that takes a mutex at level 1' always_returns omega

    local nested=destructors/nested

    edit $nested/src/main.rt '3 < this-call' '4 < this-call'
    proves $nested 'a thread with a level to spare'

    edit $nested/src/main.rt '3 < this-call' '2 < this-call'
    fails $nested "a thread whose level is below its destructor's locks" join-ends

    edit $nested/specs/Lib.antt 'exit_level = 1' 'exit_level = 0'
    fails $nested 'a destructor that locks above its declared level' drop_at_exit

    edit $nested/src/main.rt 'specs.PENDING-exit_level' '0'
