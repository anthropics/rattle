// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The class of a variable of index 64 or more is tested even under the cofibration ⊥, beside a text that is shared under many scopes.
use antt_proved::Kernel;

const APP: u64 = 7;
const LAM: u64 = 6;
const BOT: u64 = 24;
const DIM_LAM: u64 = 28;

/// Node 2 is Type 0, node 3 is [⊥] → Type 0, and node 4 is variable 64.
fn begin() -> Vec<Vec<u64>> {
    let nodes: [&[u64]; 5] = [&[BOT], &[25, 1], &[4, 0, 0, 0], &[5, 0, 0, 2, 1], &[0, 64]];
    nodes.map(Vec::from).into()
}

/// The answer to a definition in which the variable of `binder` stands as a term, and a text with so many variables has 2^`levels` scopes.
fn answer(binder: u64, variables: u64, levels: u64) -> Vec<u8> {
    let lam = |tag, back| vec![tag, 0, back];
    let mut nodes = begin();
    nodes.extend(vec![lam(LAM, 1); 64]);
    nodes.extend([lam(binder, 1), vec![0, 100]]);
    (1..variables).for_each(|k| nodes.extend([vec![0, 100 + k], vec![APP, 2, 1]]));
    (0..levels).for_each(|_| nodes.extend([lam(LAM, 1), lam(DIM_LAM, 2), vec![APP, 2, 1]]));
    nodes.push(vec![APP, 2 * variables + 3 * levels, 1]);
    nodes.extend(vec![lam(LAM, 1); 120 + variables as usize]);
    send(nodes)
}

/// Node 3 is the type, and the last node is the body under ⊥.
fn send(mut nodes: Vec<Vec<u64>>) -> Vec<u8> {
    nodes.extend([vec![BOT], vec![30, 1, 2]]);
    ask(1, &nodes, &[0, 0, 0, 3, nodes.len() as u64 - 1])
}

/// The answer to a part of this kind.
fn ask(kind: u64, nodes: &[Vec<u64>], end: &[u64]) -> Vec<u8> {
    let head = [1 << 21, 1 << 21, kind, 0, nodes.len() as u64];
    let (mut frame, mut answer) = (Vec::new(), Vec::new());
    for mut n in [&head[..], &nodes.concat(), end].concat() {
        while n >= 128 {
            frame.push(n as u8 | 128);
            n >>= 7;
        }
        frame.push(n as u8);
    }
    assert!(Kernel::open().connect().exchange(&frame, 0, &mut answer));
    answer
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_dimension_never_passes_as_a_term() {
    for (variables, levels) in [(1, 1), (1, 12), (1, 40), (192, 40), (193, 8)] {
        assert_eq!(answer(LAM, variables, levels)[0], 0);
        assert!(answer(DIM_LAM, variables, levels).starts_with(b"\x02\x09IllSorted"));
    }
    assert_eq!(answer(DIM_LAM, 2000, 40)[0], 3);
}

/// The answer to a definition in which a text with so many variables stands under terms alone, and also with variable `which` bound by `binder`.
fn twice(binder: u64, variables: u64, which: u64) -> Vec<u8> {
    let mut nodes = begin();
    (0..variables).for_each(|k| nodes.extend([vec![0, 64 + k], vec![APP, 1, 2]]));
    let depth = 64 + variables;
    nodes.extend((0..depth).map(|k| vec![if k == 64 + which { binder } else { LAM }, 0, 1]));
    nodes.extend((0..depth).map(|k| vec![LAM, 0, if k == 0 { depth + 1 } else { 1 }]));
    // (an argument is walked before its function)
    nodes.push(vec![APP, depth + 1, 1]);
    send(nodes)
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_shared_text_is_tested_under_its_second_scope() {
    for variables in [2, 192, 193, 194, 300] {
        for which in [0, variables - 1] {
            assert_eq!(twice(LAM, variables, which)[0], 0);
            assert!(twice(DIM_LAM, variables, which).starts_with(b"\x02\x09IllSorted"));
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn closed_fields_of_a_record_type_count_as_steps() {
    let mut nodes = begin();
    (0..200).for_each(|k| nodes.extend([vec![0, 400 + k], vec![APP, 2, 1]]));
    for k in 0..600 {
        let fields = [[0, nodes.len() as u64].repeat(299), vec![0, 1]].concat();
