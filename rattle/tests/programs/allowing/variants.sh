














































    edit $fallible/src/main.rt 'map.try_put(number, number).is_err()' 'map.insert(number, number).is_some()'
    edit $fallible/src/main.rt 'numbers.try_push(1).is_ok()' 'numbers.push(1); true'
    edit $frugal/src/main.rt 'half(84)' 'half(*Box::new(84))'
    edit $jumping/specs/Allows.antt '("source", no_more)' '("reading::by_skipping", allocations),
    edit $jumping/specs/Allows.antt 'Allowance, no_more' 'Allowance, allocations, no_more'
    edit $jumping/src/main.rt "$nth" "$nth Box::new(index);"
    edit $jumping/src/main.rt $'#[total]\n        '"$nth" "$nth while index > 9 {}"
    edit $library/specs/Allows.antt '"fstat", ' ''
    edit $library/specs/Allows.antt '"write"' '"wirte"'
    edit $library/specs/Allows.antt '("counting", allocations)' '("counting", allocations),
    edit $library/specs/Allows.antt 'Allowance, allocations' 'Allowance, allocations, no_more'
    edit $library/src/main.rt '(it, shared.clone())' '(super::same(it), shared.clone())'
    edit $library/src/main.rt 'mod reading' 'fn same(it: u8) -> u8 { it } mod reading'
    edit $library/src/main.rt 'std::fs::read(path).ok()' 'std::fs::remove_file(path).and(std::fs::read(path)).ok()'
    edit $listed/src/main.rt 'fn main' '#[unconfined] fn main'
    edit $listed/src/main.rt 'fn main' 'fn same(item: u8) -> u8 { item } fn main'
    edit $listed/src/main.rt 'item.wrapping_mul(2)' '*Box::new(item)'
    edit $listed/src/main.rt 'items.sort();' 'let _ = std::io::Write::flush(&mut std::io::stdout());'
    edit $listed/src/main.rt 'let mut items = [3, 1, 8];' 'let _later = async { 1u8 }; let mut items = [3, 1, 8];'
    edit $listed/src/main.rt 'pub fn median' '#[unconfined] pub fn median'
    edit $listed/src/main.rt '|item: u8| item.wrapping_mul(2)' 'super::same'
    edit $logs/src/main.rt 'call_on "write" 2' 'all_but (call_named "wirte")'
    edit $logs/src/main.rt 'call_on "write" 2' 'call_on "write" 1'
    edit $logs/src/main.rt 'io::write(2,' 'io::write(1,'
    edit $logs/src/main.rt 'io::write(2,' 'io::write(1,'
    edit $marked/proofs/Lib.antt 'pub main {𝓁} :' 'pub half {𝓁} : needs.half-needs {𝓁}
    edit $marked/src/main.rt 'all_but system_calls' any_effects
    edit $marked/src/main.rt 'number >> 1' '100 / number'
    edit $marked/src/main.rt 'number >> 1' 'number >> 2'
    edit $marked/src/main.rt 'number >> 1' 'panic!()'
    edit $quiet/src/main.rt "Vec<u8, &'a Bump>" 'Vec<u8, Global>'
    edit $quiet/src/main.rt 'numbers.try_push(2)' 'numbers.try_push(3)'
    edit $quiet/src/main.rt 'Vec::new_in(&*arena)' 'Vec::new()'
    edit $quiet/src/main.rt runs_out_of_heap no_effects
    edit $source '    {});' '    { io::stdout(); });'
    edit $source '(λ _ self. any_effects)' '(λ _ self. no_effects)'
    edit $source '(λ _ text. any_effects)' '(λ _ text. all_but system_calls)'
    edit $source 'all_but (system_calls ∪ maps_pages)' 'no_effects'
    edit $source 'best_of_two(&Plain(7))' 'best_of_two(&Boxing(7))'
    edit $source 'discard(Plain(1))' 'discard(Noisy)'
    edit $source 'if small.is_full {' 'if !small.is_full {'
    edit $source 'small.old.is_full ≡ false' 'small.old.first ≡ 0'
    edit $source 'total (λ _. no_effects)' 'total (λ _. system_calls)'
    edit $system/specs/Allows.antt '"connect", ' ''
    edit $system/specs/Allows.antt '"read", ' ''
    edit $system/specs/Allows.antt 'calls_named [ "nanosleep" ]' allocations
    edit $system/src/main.rt 'pub fn is_asked' '#[unconfined] pub fn is_asked'
    edit $system/src/main.rt 'std::env::var("ALLOWING")' 'std::env::current_dir()'
    fails $fallible "a map's insert under that ban" insert-allowed
    fails $fallible 'a push under a ban on running out' push-allowed
    fails $frugal 'an allocation that may abort' new-allowed
    fails $jumping 'collecting by an nth that allocates' by_collecting collect -effects
    fails $jumping 'skipping by an nth that may not end' by_skipping next-ends
    fails $library 'a call that is left out' read-effects
    fails $library 'a misspelled call' are_known
    fails $library 'a reader that removes its file' remove_file-effects
    fails $library 'an Rc under a ban on allocating' counting-look_up clone-effects
    fails $library 'collecting through a function with no limit' same-effects
    fails $listed 'a bound with no limit' tally -effects
    fails $listed 'a closure that allocates' new-effects
    fails $listed 'a listed function that reaches a global stream' flush-effects
    fails $listed 'an async block, which has no limit' quiet-answer -effects
    fails $logs 'a ban on a misspelled call' is_known
    fails $logs 'writing to another descriptor' IsCallOn
    fails $marked 'a division that may panic' '0 < args.number'
    fails $marked 'a panic that only its limit allows' panics_only_if
    fails $quiet 'a push that may not abort' runs_out_of_heap
    fails $quiet 'pushing on the global heap' alloc-Global-Value
    fails $system 'a connection that is left out' connect-effects
    fails $system 'a part of the environment that takes a system call' current_dir-effects
    fails $system 'a read that is left out' read_line-effects
    fails $system 'a sleep that is left out' sleep-effects
    fails allowing 'a bound that may do anything' best_of_two-allowed
    fails allowing 'a closure that may make system calls' call-allowed
    fails allowing 'a closure that reaches a global stream' stdout-allowed
    fails allowing 'a drop that may do anything' discard-allowed
    fails allowing 'a push that allocates when it has room' push-allowed
    fails allowing 'a push that may be full' push-allowed
    fails allowing 'an impl that allocates' new-allowed
    fails allowing 'printing through a global stream' stdout-allowed
    local fallible=allowing/fallible
    local jumping=allowing/jumping nth='fn nth(&mut self, index: usize) -> Option<u8> {'
    local library=allowing/library
    local listed=allowing/listed
    local logs=allowing/logs frugal=allowing/frugal
    local marked=allowing/marked
    local quiet=arena/tests/quiet
    local source=allowing/src/main.rt
    local system=allowing/system
    proves $logs 'a claim with another limit'
    proves $marked 'another shift'
    proves $quiet 'another number'
    proves allowing 'a tighter limit'
  ("counting::look_up", no_more)'
  ("source", no_more),
  ("source::impl-Iterator-for-Ones::nth", allocations)'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The variants of this program, for ../variants.sh.
check_allowing() {
half = record { panic!abort-allowed = λ _ _ _ _. (tt, tt) }
pub main {𝓁} :'
}
