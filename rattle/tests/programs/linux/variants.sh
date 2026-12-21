# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that make raw system calls.

check_linux() {
    edit linux/unclaimed/src/main.rt '[0; 4]' '[0; 8]'
    proves linux/unclaimed 'a larger buffer'

    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"none"'
    fails linux/unclaimed 'a path with no zero' 'open-requires-clause-string_1'

    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"no\0ne\0"'
    fails linux/unclaimed 'a path with two zeros' 'open-requires-clause-string_1'

    edit linux/unclaimed/src/main.rt 'open(b"none\0", O_NOCTTY' 'open(b"none\0", 0'
    fails linux/unclaimed $'flags that the table doesn\'t allow' 'open-requires-clause-may_pass'

    edit linux/unclaimed/src/main.rt '[0; 144]' '[0; 143]'
    fails linux/unclaimed 'a short struct' 'fstat-requires'

    edit linux/unclaimed/src/main.rt 'b"hi\n"' 'b""'
    proves linux/unclaimed 'an empty buffer'

    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 15]), None'
    fails linux/unclaimed 'a short struct in an option' 'clock_nanosleep-requires-clause-bytes_3'

    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 16]), Some(&mut [0; 16])'
    fails linux/unclaimed 'a pointer where the table wants null' 'clock_nanosleep-requires-clause-may_pass'

    edit linux/unclaimed/src/main.rt '(0, None, 0, 0)' '(0, None, 56, 0)'
    fails linux/unclaimed 'a null pointer with a size' 'sched_getattr-requires-clause-buffer_2_not_empty'
