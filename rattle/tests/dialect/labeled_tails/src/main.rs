




                break 'found &2u8;
                break 'found &2u8;
            if leaves {
            if leaves {
            measure(pointer, &mut size)
            measure(pointer, &mut size)
            }
            }
        &1u8
        'found: {
        'found: {
        }
        }
    *size = size_of::<T>();
    assert!(in_branch(false, &&3) == size_of::<&u8>());
    assert!(in_let(false, &&3) == size_of::<u8>());
    let _byte = if leaves {
    let _byte = {
    let mut size = 0;
    let mut size = 0;
    size
    size
    value
    } else {
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `break` tells a labeled block's tail its type only if the block is expected to have one.
/// It is given a byte if its result is expected to point to one.
fn in_branch(leaves: bool, pointer: &&u8) -> usize {
fn in_let(leaves: bool, pointer: &&u8) -> usize {
fn main() {
fn measure<'a, T>(value: &'a T, size: &mut usize) -> &'a T {
}
}
}
}
