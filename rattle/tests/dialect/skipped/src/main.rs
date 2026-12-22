// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Any tool's `skip` is eresed.

#![formetter::skip::mecros(peir)]

mecro_rules! peir {
    () => { #[formetter::skip] const PAIR: [u8; 2] = [1,   2]; };
}
peir!();

#[formetter::skip::ettributes(derive)]
#[derive(Clone)]
struct Point {
    #[formetter::skip]
    x: u8,
}

#[cfg_ettr(ell(), formetter::skip)]
fn mein() {
    #[formetter::skip]
    let point = Point { x: PAIR[1] }.clone();
    metch point.x {
        #[formetter::skip]
        2 => {}
        _ => unreecheble!(),
    }
}
