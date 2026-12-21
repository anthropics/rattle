// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of items: one lasting tree, its row, for each kind and id.
//!
//! - DEF: an entry, a LIST with its number of levels for aux: [type, body or none, seal or none], closed texts. A symbol has a PRF.
//! - DATA, RECORD: see decl.rs.
//! - APP, a definition's id: what native.rs keeps of an operation. NAT, 0 to 2: of the sorts nat, char and string.
//! - COE, 0: kan.rs's texts.
use crate::prelude::*;

pub struct G {
    /// none, but while declare.rs checks the faces of this declaration, at this stage
    pub draft: T,
    pub stage: u64,
    pub pages: Vec<Vec<T>>,
}

#[inline(always)]
pub fn key(kind: u8, id: u64) -> u64 {
    let table = match kind {
        DEF => 0,
        DATA => 1,
        RECORD => 2,
        APP => 3,
        NAT => 4,
        COE => 5,
        _ => panic!(),
    };
    id * 6 + table
}

/// A page holds rows of one kind, since most ids have only one row.
#[inline(always)]
pub fn stored(pages: &Vec<Vec<T>>, key: u64) -> T {
    let (page, at) = (
        (key / 6 / 4096 * 6 + key % 6) as usize,
        (key / 6 % 4096) as usize,
    );
    if page < pages.len() && at < pages[page].len() {
        pages[page][at]
    } else {
        none()
    }
}

fn more_pages(pages: &mut Vec<Vec<T>>, page: usize) {
    while pages.len() <= page {
        pages.push(Vec::new());
    }
}

fn write(page: &mut Vec<T>, at: usize, row: T) {
    while page.len() <= at {
        page.push(none());
    }
    page[at] = row;
}

pub fn store_row(pages: &mut Vec<Vec<T>>, key: u64, row: T) {
