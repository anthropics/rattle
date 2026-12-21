











        (key / 6 % 4096) as usize,
        (key / 6 / 4096 * 6 + key % 6) as usize,
        _ => panic!(),
        APP => 3,
        assert!(tag(c) >= DATA && tag(c) <= ELIM);
        COE => 5,
        crate::decl::constant_type(item(m, g, DATA, aux(c) / PAIR), c)
        crate::decl::record_former(r)
        DATA => 1,
        DEF => 0,
        kid(entry(m, g, c), 0)
        kid(it, 1)
        let r = item(m, g, RECORD, aux(c));
        NAT => 4,
        none()
        none()
        page.push(none());
        pages.push(Vec::new());
        pages[page][at]
        RECORD => 2,
        return none();
        want(!is_none(kid(c, 0)), LEVEL_ARITY);
        want(crate::decl::levels(r) == len(kid(c, 0)) as u64, LEVEL_ARITY);
    );
    /// none, but while declare.rs checks the faces of this declaration, at this stage
    advice::door::read(&mut m.adv, kind, id);
    id * 6 + table
    if advice::door::opens(&mut m.adv, cx, c, it) {
    if page < pages.len() && at < pages[page].len() {
    if tag(c) != DEF {
    if tag(c) == DEF {
    it
    let (page, at) = (
    let it = entry(m, g, c);
    let it = item(m, g, DEF, aux(c));
    let page = (key / 6 / 4096 * 6 + key % 6) as usize;
    let row = find(g, kind, id);
    let table = match kind {
    more_pages(pages, page);
    page[at] = row;
    pub draft: T,
    pub pages: Vec<Vec<T>>,
    pub stage: u64,
    row
    stored(&g.pages, key(kind, id))
    want(!is_none(kid(c, 0)), LEVEL_ARITY);
    want(!is_none(row), UNKNOWN_DEFINITION);
    want(aux(it) == len(kid(c, 0)) as u64, LEVEL_ARITY);
    want(tag(it) == LIST, LEVEL_ARITY);
    while page.len() <= at {
    while pages.len() <= page {
    write(&mut pages[page], (key / 6 % 4096) as usize, row);
    }
    }
    }
    }
    }
    }
    } else if tag(c) == RECORD {
    } else {
    } else {
    } else {
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! - APP, a definition's id: what native.rs keeps of an operation. NAT, 0 to 2: of the sorts nat, char and string.
//! - COE, 0: kan.rs's texts.
//! - DATA, RECORD: see decl.rs.
//! - DEF: an entry, a LIST with its number of levels for aux: [type, body or none, seal or none], closed texts. A symbol has a PRF.
//! The table of items: one lasting tree, its row, for each kind and id.
/// A page holds rows of one kind, since most ids have only one row.
/// The body of a DEF likewise; none if it has none, or its seal is shut. A body that is still to come is a limit.
/// The entry of a DEF, which has its number of levels.
/// The same of what must stand. The read is noted: of APP and NAT as a native answer.
/// The type of a constant (DEF to ELIM), as a closed text under the constant's levels, its kid 0.
/// What stands under a kind and an id, or none. No read is noted.
fn more_pages(pages: &mut Vec<Vec<T>>, page: usize) {
fn write(page: &mut Vec<T>, at: usize, row: T) {
pub fn body_text(m: &mut M, g: &G, cx: T, c: T) -> T {
pub fn entry(m: &mut M, g: &G, c: T) -> T {
pub fn find(g: &G, kind: u8, id: u64) -> T {
pub fn item(m: &mut M, g: &G, kind: u8, id: u64) -> T {
pub fn key(kind: u8, id: u64) -> u64 {
pub fn store_row(pages: &mut Vec<Vec<T>>, key: u64, row: T) {
pub fn stored(pages: &Vec<Vec<T>>, key: u64) -> T {
pub fn type_text(m: &mut M, g: &G, c: T) -> T {
pub struct G {
use crate::prelude::*;
}
}
}
}
}
}
}
}
}
}
}
