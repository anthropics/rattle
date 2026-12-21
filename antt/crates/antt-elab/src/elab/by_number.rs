



            "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15",
            "16", "17", "18", "19", "20", "21", "22", "23", "24", "25", "26", "27", "28", "29",
            "30", "31",
        (c.data.0.to_string().into(), c.con.to_string().into())
        ];
        const NUMBERS: [&str; antt_terms::native::MAX_EXTENSIONS] = [
        d.0.to_string().into()
        format!("{}.{}", s.data.0, s.sort).into()
        NUMBERS[x.index()]
        r.0.to_string().into()
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
    fn def_name(&self, d: DefId) -> std::sync::Arc<str> {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Names for digests of terms within one session.
/// What a term refers to, written by its number.
impl antt_text::digest::RefNames for ByNumber {
pub(crate) struct ByNumber;
use antt_terms::syntax::DefId;
}
