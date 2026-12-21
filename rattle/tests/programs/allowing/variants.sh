# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The variants of this program, for ../variants.sh.

check_allowing() {
    local source=allowing/src/main.rt

    edit $source 'all_but (system_calls ∪ maps_pages)' 'no_effects'
    proves allowing 'a tighter limit'

    edit $source '    {});' '    { io::stdout(); });'
    fails allowing 'a closure that reaches a global stream' stdout-allowed

    edit $source 'total (λ _. no_effects)' 'total (λ _. system_calls)'
    fails allowing 'a closure that may make system calls' call-allowed

    edit $source '(λ _ text. any_effects)' '(λ _ text. all_but system_calls)'
    fails allowing 'printing through a global stream' stdout-allowed

    edit $source 'best_of_two(&Plain(7))' 'best_of_two(&Boxing(7))'
    fails allowing 'a bound that may do anything' best_of_two-allowed

    edit $source '(λ _ self. any_effects)' '(λ _ self. no_effects)'
    fails allowing 'an impl that allocates' new-allowed

    edit $source 'discard(Plain(1))' 'discard(Noisy)'
    fails allowing 'a drop that may do anything' discard-allowed

    edit $source 'small.old.is_full ≡ false' 'small.old.first ≡ 0'
    fails allowing 'a push that may be full' push-allowed

    edit $source 'if small.is_full {' 'if !small.is_full {'
    fails allowing 'a push that allocates when it has room' push-allowed

    local logs=allowing/logs frugal=allowing/frugal

    edit $logs/src/main.rt 'io::write(2,' 'io::write(1,'
    fails $logs 'writing to another descriptor' IsCallOn

    edit $logs/src/main.rt 'io::write(2,' 'io::write(1,'
    edit $logs/src/main.rt 'call_on "write" 2' 'call_on "write" 1'
    proves $logs 'a claim with another limit'

    edit $logs/src/main.rt 'call_on "write" 2' 'all_but (call_named "wirte")'
    fails $logs 'a ban on a misspelled call' is_known

    edit $frugal/src/main.rt 'half(84)' 'half(*Box::new(84))'
    fails $frugal 'an allocation that may abort' new-allowed

    local listed=allowing/listed

    edit $listed/src/main.rt 'items.sort();' 'let _ = std::io::Write::flush(&mut std::io::stdout());'
    edit $listed/src/main.rt 'pub fn median' '#[unconfined] pub fn median'
    edit $listed/src/main.rt 'fn main' '#[unconfined] fn main'
    fails $listed 'a listed function that reaches a global stream' flush-effects

    edit $listed/src/main.rt 'item.wrapping_mul(2)' '*Box::new(item)'
    fails $listed 'a closure that allocates' new-effects

    edit $listed/src/main.rt '|item: u8| item.wrapping_mul(2)' 'super::same'
    edit $listed/src/main.rt 'fn main' 'fn same(item: u8) -> u8 { item } fn main'
    fails $listed 'a bound with no limit' tally -effects

    local jumping=allowing/jumping nth='fn nth(&mut self, index: usize) -> Option<u8> {'

    edit $jumping/src/main.rt $'#[total]\n        '"$nth" "$nth while index > 9 {}"
    fails $jumping 'skipping by an nth that may not end' by_skipping next-ends

    edit $jumping/src/main.rt "$nth" "$nth Box::new(index);"
    edit $jumping/specs/Allows.antt 'Allowance, no_more' 'Allowance, allocations, no_more'
    edit $jumping/specs/Allows.antt '("source", no_more)' '("reading::by_skipping", allocations),
  ("source", no_more),
  ("source::impl-Iterator-for-Ones::nth", allocations)'
    fails $jumping 'collecting by an nth that allocates' by_collecting collect -effects
