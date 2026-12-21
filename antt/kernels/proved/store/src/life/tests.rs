











                            .filter_map(|i| i.checked_sub((t == 97 || t == 96 && j > 0) as usize)),
                        k.1.iter()
                        word(cell(&memo, kind, cx, at)),
                        word(get(&memo, kind, cx, cx, at, cx))
                    && same(x, mk(h, t, a, &kids))
                    );
                    .insert((kind, word(cx), word(at)), word(x))
                    .unwrap_or(word(none()));
                    [
                    [was; 2]
                    ],
                    all[all.len() - 1 - below(all.len().min(9))].0,
                    all[below(2)].0,
                    below(2) as u8,
                    free.extend(
                    free.is_empty(),
                    free.last().map_or(0, |i| i + 1)
                    made.push(mk(&mut h, 20, i as u64 % 2, &[made[i / 2], made[i / 7]]));
                    names,
                    params,
                    || free.is_subset(&(0..listed(x)).map(|k| listed_at(x, k)).collect())
                (
                (below(9) as u64) << below(61)
                (names, params) = (names.max(k.2), params | k.3);
                (top(x), has_params(x), closed(x), loose(x)),
                )
                );
                );
                0
                1 + below(4)
                assert_eq!(
                below(if step % 3 == 0 { 200 } else { 3 }) as u64
                BTreeSet::new(),
                cells.clear();
                for i in 0..STEPS {
                forget(&mut memo);
                if t != CLO || j > 0 {
                if t == FVAR { a + 1 } else { 0 },
                kids.iter().enumerate().all(|(i, &k)| same(kid(x, i), k))
                kids.push(k.0);
                let (kind, cx, at) = (
                let k = &all[all.len() - 1 - below(reach)];
                let mut made = vec![mk(&mut h, BVAR, 0, &[])];
                let reach = all.len().min(1 << below(18));
                let was = cells
                listed(x) == 0
                put(&mut memo, kind, cx, cx, at, cx, x);
                set_cell(&mut memo, kind, cx, at, x);
                t == PARAM,
                vec![],
                Vec::from_iter(made.into_iter().map(word))
                }
                }
            "-c",
            &format!("ulimit {flag} 1048576 && LIMITED=1 exec \"$0\" --exact {test}"),
            &mut lasting_heap
            &mut task_heap
            (first, h)
            (t, count) = (mk(h, 24, count % 2, &[t; 16]), count + 1);
            );
            );
            );
            );
            .is::<NoRoom>()
            .map(|it| it.join().expect("no panic"))
            .map(|k| s.spawn(move || work(k)))
            .unwrap_err()
            .wrapping_add(1442695040888963407);
            .wrapping_mul(6364136223846793005)
            all.push((x, free, names, params));
            assert!(
            assert!(
            assert!(fill(h) > 1 << 28);
            assert!(free.range(..64).all(|i| mask(x) >> i & 1 == 1));
            assert!(k == 3 || first == second);
            assert_eq!(
            assert_eq!((tag(x), aux(x), len(x)), (t, a, kids.len()));
            for _ in 0..3 {
            for j in 0..n {
            free.extend((t == BVAR).then_some(a as usize));
            if step % (STEPS / 3) == STEPS / 4 {
            let (first, second) = (words(), words());
            let (h, memo) = &mut tasks[k];
            let (mut h, _) = joined(pool, k == 3);
            let (mut kids, mut free, mut names, mut params) = (
            let a = if t == NAT {
            let mut words = || {
            let n = if matches!(t, BVAR | PARAM | NAT) {
            let t = [BVAR, FVAR, PARAM, NAT, NAT, CLO, 20, 21, 96, 97][below(10)];
            let x = mk(h, t, a, &kids);
            made.push((x, t, a, kids));
            reset(h, memo, usize::MAX);
            }
            }
            }
            } else {
            } else {
            };
            };
            };
        (0..1 << 12).fold(none(), |t, _| mk(&mut h, 20, 0, &[t]))
        (h, memo)
        (seed >> 33) as usize % n
        // SAFETY: no tree outlives `fill`.
        [0, 1, 2, 3]
        ]);
        all.truncate(if round == 0 { usize::MAX } else { kept });
        assert!(fill(&mut lasting) > 1 << 29);
        assert!(owns(&draft, longer) && !owns(&draft, lasting));
        assert!(said.contains("ok. 1 passed"), "{said}");
        assert!(same(again, longer) && owns(&h, next));
        assert!(same(shared, lasting) && same(kid(kid(longer, 0), 0), lasting));
        for (x, t, a, kids) in made {
        for k in [30, 31, 30] {
        for step in 0..STEPS {
        join(&mut h, pool, draft);
        let (mut h, memo) = new(true, 0, 1 << 30);
        let (mut lasting, mut tasks) = (heap(true).0, Vec::from_iter((0..32).map(|_| heap(false))));
        let (mut made, mut cells) = (Vec::new(), HashMap::new());
        let [shared, longer] = [0, 2].map(|more| chain(&mut draft, 5 * round + more));
        let again = mk(&mut draft, 20, aux(longer), &[kid(longer, 0), none()]);
        let h = if round == 0 {
        let heap = |lasting| unsafe { new(lasting, 0, 1 << 37) };
        let kept = all.len();
        let lasting = chain(&mut h, 5 * round);
        let mut sh = std::process::Command::new("sh");
        let next = chain(&mut h, 5 * round + 1);
        let said = sh.arg(std::env::current_exe().unwrap()).output().unwrap();
        let said = String::from_utf8_lossy(&said.stdout);
        let work = |k| {
        loop {
        reset(&mut draft, &mut memo, usize::MAX);
        reset(&mut task_heap, &mut memo, usize::MAX);
        seed = seed
        sh.args([
        std::panic::catch_unwind::<_, ()>(grow)
        }
        }
        }
        }
        } else {
        };
        };
    );
    // SAFETY: each round ends by forgetting its trees.
    // SAFETY: it is never reset, and it is dropped after the last read.
    // SAFETY: no tree is kept.
    // SAFETY: no tree is kept.
    // SAFETY: the tests keep each heap to their end, and read no tree of a draft after its round.
    assert!(
    assert!(all[0].0 == all[1].0 && all[0].0 == all[2].0);
    assert!(end.is_err_and(|e| e.is::<Full>()) && used(&h) <= 1 << 12);
    assert!(same((0..count).fold(t, |t, _| kid(t, 15)), none()));
    for flag in ["-v", "-d"].into_iter().filter(|_| !inner) {
    for round in 0..4 {
    for round in 1..4 {
    if is_limited("life::tests::heaps_take_what_they_need_and_give_it_back") {
    inner
    let ((mut h, _), (mut draft, mut memo)) = (joined(&pool, false), joined(&pool, true));
    let (mut h, mut memo) = unsafe { new(false, !0, 1 << 37) };
    let (mut h, mut memo) = unsafe { new(true, 0, 1 << 20) };
    let (mut lasting_heap, _) = unsafe { new(true, 0, 1 << 37) };
    let (mut t, mut count) = (none(), 0);
    let (mut task_heap, mut memo) = unsafe { new(false, 1 << CLO | 1 << 20, 1 << 37) };
    let all = std::thread::scope(|s| {
    let chain = |h: &mut Heap, n| (0..n).fold(none(), |t, k| mk(h, 20, k % 2, &[t, none()]));
    let end = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let grow = std::panic::AssertUnwindSafe(|| {
    let inner = std::env::var("LIMITED").is_ok();
    let mut all = vec![(none(), BTreeSet::<usize>::new(), 0, false)];
    let mut below = move |n: usize| {
    let mut seed = 1u64;
    let pool = &Pool::open();
    let pool = Pool::open();
    reset(&mut h, &mut memo, 0);
    reset(&mut h, &mut memo, 1 << 12);
    unsafe {
    used(h)
    }
    }
    }
    }
    }
    }));
    });
    });
    };
#[cfg_attr(miri, ignore = "it starts a process")]
#[should_panic]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The proof leaves out raw.rs, and that equal trees are one word. Both are tested here against plain data.
/// A heap that shares the pool's nodes.
/// If not, it has run the test again in a process of its own, under a limit of 1 GiB.
/// Makes a chain of nodes until there is no room, and reads it back.
const STEPS: usize = if cfg!(miri) { 60 } else { 100_000 };
fn a_draft_shares_what_lasts_and_adds_nothing_to_it() {
fn a_lasting_heap_is_not_reset() {
fn fill(h: &mut Heap) -> usize {
fn heaps_take_what_they_need_and_give_it_back() {
fn is_limited(test: &str) -> bool {
fn joined(pool: &Pool, draft: bool) -> (Heap, Memo) {
fn random_trees_read_back() {
fn the_limit_unwinds() {
fn threads_make_equal_trees_as_one_word() {
use crate::*;
use std::collections::{BTreeSet, HashMap};
}
}
}
}
}
}
}
}
}
