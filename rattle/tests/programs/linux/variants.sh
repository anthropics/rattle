


















    # A function that is refused has no goals to answer.
    edit linux/exists/proofs/Lib.antt "$answers" ''
    edit linux/exists/src/main.rt $'b\'n\'' $'b\'m\''
    edit linux/exists/src/main.rt 'close(answer as u32)' 'close(1)'
    edit linux/exists/src/main.rt 'return 1;' 'linux::exit_group(0);'
    edit linux/exists/src/main.rt 'unsafe { linux::close(answer as u32) };' ''
    edit linux/others/src/main.rt '&mut message, 2,' '&mut message, 3,'
    edit linux/others/src/main.rt 'terminal = [0, 1,' 'terminal = [0, 0,'
    edit linux/unclaimed/src/main.rt '#[unconfined]' '#[total] #[unconfined] fn waits(file: u32) { unsafe { linux::close(file) }; } #[unconfined]'
    edit linux/unclaimed/src/main.rt '#[unconfined]' '#[total] #[unconfined] fn waits(pipe: u32) { linux::read(pipe, &mut [0; 1]); } #[unconfined]'
    edit linux/unclaimed/src/main.rt '#[unconfined]' 'fn confined() { unsafe { linux::close(9) }; } #[unconfined]'
    edit linux/unclaimed/src/main.rt '(0, None, 0, 0)' '(0, None, 56, 0)'
    edit linux/unclaimed/src/main.rt '[0; 144]' '[0; 143]'
    edit linux/unclaimed/src/main.rt '[0; 4]' '[0; 8]'
    edit linux/unclaimed/src/main.rt 'b"hi\n"' 'b""'
    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"no\0ne\0"'
    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"none"'
    edit linux/unclaimed/src/main.rt 'open(b"none\0", O_NOCTTY' 'open(b"none\0", 0'
    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 15]), None'
    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 16]), Some(&mut [0; 16])'
    fails linux/exists 'an exit under a claim' 'may do any IO'
    fails linux/exists 'closing another descriptor' 'close-always'
    fails linux/exists 'leaving it open' main-returns
    fails linux/exists 'opening another file' 'open-answer-always'
    fails linux/others 'a text longer than its buffer' 'msgrcv-requires-clause-buffer_2'
    fails linux/others 'flags in memory that the table forbids' 'requires-clause-may_start'
    fails linux/unclaimed $'flags that the table doesn\'t allow' 'open-requires-clause-may_pass'
    fails linux/unclaimed 'a call from code with no IO' 'may do any IO'
    fails linux/unclaimed 'a close in total code' 'close-ends'
    fails linux/unclaimed 'a null pointer with a size' 'sched_getattr-requires-clause-buffer_2_not_empty'
    fails linux/unclaimed 'a path with no zero' 'open-requires-clause-string_1'
    fails linux/unclaimed 'a path with two zeros' 'open-requires-clause-string_1'
    fails linux/unclaimed 'a pointer where the table wants null' 'clock_nanosleep-requires-clause-may_pass'
    fails linux/unclaimed 'a read in total code' 'read-ends'
    fails linux/unclaimed 'a short struct in an option' 'clock_nanosleep-requires-clause-bytes_3'
    fails linux/unclaimed 'a short struct' 'fstat-requires'
    local answers=$(sed -n '/^pub main-/,$p' "$here/linux/exists/proofs/Lib.antt")
    proves linux/unclaimed 'a larger buffer'
    proves linux/unclaimed 'an empty buffer'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The cases of variants.sh that make raw system calls.
check_linux() {
}
