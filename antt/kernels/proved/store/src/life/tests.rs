// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The proof leaves out raw.rs, and that equal trees are one word. Both are tested here against plain data.

use crate::*;
use std::collections::{BTreeSet, HashMap};

const STEPS: usize = if cfg!(miri) { 60 } else { 100_000 };

#[test]
fn random_trees_read_back() {
    let mut seed = 1u64;
    let mut below = move |n: usize| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    // SAFETY: it is never reset, and it is dropped after the last read.
    let (mut lasting_heap, _) = unsafe { new(true, 0, 1 << 37) };
    // SAFETY: each round ends by forgetting its trees.
    let (mut task_heap, mut memo) = unsafe { new(false, 1 << CLO | 1 << 20, 1 << 37) };
    let mut all = vec![(none(), BTreeSet::<usize>::new(), 0, false)];
    for round in 0..4 {
        let kept = all.len();
        reset(&mut task_heap, &mut memo, usize::MAX);
        let h = if round == 0 {
            &mut lasting_heap
        } else {
            &mut task_heap
        };
        let (mut made, mut cells) = (Vec::new(), HashMap::new());
        for step in 0..STEPS {
            let t = [BVAR, FVAR, PARAM, NAT, NAT, CLO, 20, 21, 96, 97][below(10)];
            let a = if t == NAT {
                (below(9) as u64) << below(61)
            } else {
                below(if step % 3 == 0 { 200 } else { 3 }) as u64
            };
            let n = if matches!(t, BVAR | PARAM | NAT) {
                0
            } else {
                1 + below(4)
            };
            let (mut kids, mut free, mut names, mut params) = (
                vec![],
                BTreeSet::new(),
                if t == FVAR { a + 1 } else { 0 },
                t == PARAM,
            );
            free.extend((t == BVAR).then_some(a as usize));
            for j in 0..n {
                let reach = all.len().min(1 << below(18));
                let k = &all[all.len() - 1 - below(reach)];
                kids.push(k.0);
                (names, params) = (names.max(k.2), params | k.3);
                if t != CLO || j > 0 {
                    free.extend(
                        k.1.iter()
                            .filter_map(|i| i.checked_sub((t == 97 || t == 96 && j > 0) as usize)),
                    );
                }
            }
            let x = mk(h, t, a, &kids);
            assert_eq!(
                (top(x), has_params(x), closed(x), loose(x)),
                (
                    names,
                    params,
                    free.is_empty(),
                    free.last().map_or(0, |i| i + 1)
                )
            );
            assert!(free.range(..64).all(|i| mask(x) >> i & 1 == 1));
            assert!(
                listed(x) == 0
                    || free.is_subset(&(0..listed(x)).map(|k| listed_at(x, k)).collect())
            );
            all.push((x, free, names, params));
            made.push((x, t, a, kids));
            for _ in 0..3 {
                let (kind, cx, at) = (
                    below(2) as u8,
                    all[below(2)].0,
                    all[all.len() - 1 - below(all.len().min(9))].0,
                );
                let was = cells
                    .insert((kind, word(cx), word(at)), word(x))
                    .unwrap_or(word(none()));
                assert_eq!(
                    [
                        word(cell(&memo, kind, cx, at)),
                        word(get(&memo, kind, cx, cx, at, cx))
                    ],
                    [was; 2]
                );
                set_cell(&mut memo, kind, cx, at, x);
                put(&mut memo, kind, cx, cx, at, cx, x);
            }
            if step % (STEPS / 3) == STEPS / 4 {
                forget(&mut memo);
                cells.clear();
            }
        }
        for (x, t, a, kids) in made {
            assert_eq!((tag(x), aux(x), len(x)), (t, a, kids.len()));
            assert!(
                kids.iter().enumerate().all(|(i, &k)| same(kid(x, i), k))
                    && same(x, mk(h, t, a, &kids))
            );
        }
        all.truncate(if round == 0 { usize::MAX } else { kept });
    }
}

/// A heap that shares the pool's nodes.
