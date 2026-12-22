













            "{who}: get_level (left) is not the level interned"
            "{who}: get_lit of a literal of {bytes} bytes is not what was interned"
            "{who}: level() does not find the driver's id"
            "{who}: lit() does not find the driver's id of a literal of {bytes} bytes"
            "{who}: name() does not find the driver's id of a name of {bytes} bytes"
            "{who}: name_str of a name of {bytes} bytes is not what was interned"
            &*read == n.as_str(),
            &ts.get_level(*id),
            &ts.get_lit(*id) == l,
            (*id, false),
            *id,
            *id,
            [(0, 0), (7, 0), (u32::MAX - 6, 0), (1, 3)].map(|(c, more)| level(params, c, more))
            bytes: bytes(n).into(),
            ext: opaque,
            found,
            l,
            ts.level(l.clone()),
            ts.name(n),
        "byte strings"
        "children lists a part of a literal"
        "children_under lists a part of a literal"
        "opaque"
        "shape has no arm for a literal, or gives it a part"
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .collect();
        .expect("the extension is registered");
        .expect("the extension is registered");
        .flat_map(|n| ["a", "λ", "ℕ"].map(|letter| letter.repeat(n)))
        .flat_map(|params| {
        .get("opaque")
        .get("opaque")
        .into_iter()
        .into_iter()
        .map(|l| (l.clone(), ts.level(l)))
        .map(|l| (l.clone(), ts.lit(l).0))
        .map(|n| (n.clone(), ts.name(&n)))
        .map(|n| Lit {
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        bytes: bytes(3).into(),
        ext: opaque,
        l.max(&Level::param(LevelParam(k), c + k))
        let bytes = l.bytes.len();
        let bytes = n.len();
        let found = ts.lit(l.clone());
        let read = ts.name_str(*id);
        panic!("map_shape hands over a part of a literal")
        ts.children(t).is_empty(),
        ts.children_under(t).is_empty(),
        ts.shape(t).is_some_and(|(_, parts)| parts.is_empty()),
        })
        })
    (0..more).fold(l, |l, _| l.plus(u32::MAX).expect("far below the limit"))
    (0..n).map(|i| (i % 251) as u8).collect()
    );
    );
    );
    // (not assert_eq!, which would print up to 210,000 bytes twice)
    // (the last lies past 2¹⁶ bytes of payload)
    // A task's arena is `Terms::over` the shared tables. (`Globals::in_task` would not do: its
    // and a parameter past 16 bits
    // evaluator reads the session's own arena, which is the driver's.)
    // no letter, one, 300 and 70,000, in letters of one, two and three bytes
    // no parameter to six; offsets of one byte, of four, and past 32 bits; then the arithmetic limit,
    assert!(
    assert!(
    assert!(
    assert!(task.is_scratch());
    assert_eq!(again, Some(t), "map_shape made another node of a literal");
    assert_eq!(ts.shift(t, 0, 5), t, "shift made another node of a literal");
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    for (l, id) in levels {
    for (l, id) in literals {
    for (n, id) in names {
    let (id, _) = ts.lit(Lit {
    let (opaque, _) = NativeRegistry::new(&EXTENSIONS)
    let (opaque, _) = NativeRegistry::new(&EXTENSIONS)
    let again = ts.map_shape(t, &mut |_, _| {
    let far = [(LevelParam(0), Level::LIMIT), (LevelParam(u32::MAX), 1)];
    let l = (0..params).fold(Level::constant(c), |l, k| {
    let levels: Vec<_> = (levels.into_iter())
    let literals: Vec<_> = [0, 1, 255, 256, 70_000, 257]
    let mut levels: Vec<Level> = (0..=6)
    let names: Vec<_> = [0, 1, 300, 70_000]
    let t = ts.add(Tm::Lit(id));
    let task = Terms::over(ts.shared());
    let ts = &Terms::new();
    let ts = &Terms::new();
    levels.push(Level::from_summands(Level::LIMIT, &far).expect("at the limit, not past it"));
    levels: &[(Level, LevelId)],
    literals: &[(Lit, LitId)],
    names: &[(String, Name)],
    reads(&task, "a task", &levels, &names, &literals);
    reads(ts, "the driver", &levels, &names, &literals);
    ts.settle();
    ts: &Terms,
    who: &str,
    }
    }
    }
    }
    }
    });
    });
    });
#[derive(Debug)]
#[test]
#[test]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A session has one arena that writes (`Terms::new`: the driver), and tasks that read it (`Terms::over`).
//! in the shared tables, which tasks read. Both must read the same.
//! The driver keeps each level, name and literal twice: as a value, which it reads itself, and as bytes
/// `max(c, α₀ + c, α₁ + c + 1, …)` over `params` parameters, all of it raised by `more` × (2³² − 1).
/// `n` bytes that repeat every 251 places. 251 divides no power of two, so bytes read at an offset
/// A literal is a leaf to every walk.
/// An extension to own the literals. The arena asks it nothing.
/// that has lost its high bits differ from the bytes written.
/// What `who` reads of each id is what was interned, and interning the same thing again finds the id.
fn a_literal_has_no_parts() {
fn a_task_reads_what_the_driver_interned() {
fn bytes(n: usize) -> Vec<u8> {
fn level(params: u32, c: u32, more: u32) -> Level {
fn reads(
impl NativeExtension for Opaque {
static EXTENSIONS: [ExtensionRef; 1] = [&Opaque];
struct Opaque;
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::syntax::{LevelId, Lit, LitId, Name, Terms, Tm};
}
}
}
}
}
}
