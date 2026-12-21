// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a function that matches through index equations comes to its clause's right side in one layer of unfolding. The compiler of matches writes its calls of
//! `J`, `J'`, `Y.ap_c` and `Y.no_confusion` out as eliminators (`written_out`). Called by name they stay folded, and
//! conversion unfolds the other side first: each declaration below then runs `big`, which takes some 130,000 steps.

use std::path::Path;

/// Each declaration, with the most steps that its elaboration may take, and its kernel tasks likewise.
const AT_MOST: &[(&str, u64)] = &[
    ("clause-refl", 600),
    ("clause-fin", 600),
    ("clause-three", 600),
    ("clause-below", 600),
    ("cases-refl", 5_000),
    ("cases-fin", 30_000),
    ("cases-vec", 10_000),
    ("cases-three", 20_000),
    ("cases-below", 20_000),
];

#[test]
