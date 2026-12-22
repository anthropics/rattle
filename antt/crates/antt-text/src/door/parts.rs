



                a,
                b,
                body,
                id,
                kind,
                levels,
                None => r.nodes(g)?,
                rank,
                Some(how) => r.shared_nodes(g, how)?,
                ty,
                ty: r.term()?,
            (0, ty, tm) => Statement::Holds { ty, tm },
            (1, a, b) => Statement::EqualTypes { a, b },
            (2, a, b) => Statement::Equal {
            _ => return None,
            let (kind, ty) = (r.bytes.byte().filter(|it| *it <= 4)?, r.term()?);
            let (levels, rank) = (r.list(Reader::text)?, r.bytes.number()?);
            let body = if kind == 0 { Some(r.term()?) } else { None };
            match how {
            Part::Data(id, r.data_sig(g, name)?)
            Part::Def {
            r.own = Some((id, DataId(id)));
            }
            }
            },
        *nodes = r.nodes;
        /// as on the wire
        1 => {
        2 => {
        3 => Part::Record(id, r.record_sig(g, name)?),
        _ => return None,
        body: Option<TmId>,
        bytes: Bytes(bytes),
        id: u32,
        kind: u8,
        let (first, levels) = (r.list(Reader::def)?, r.list(Reader::text)?);
        let statement = match (r.bytes.byte()?, r.term()?, r.term()?) {
        levels: Vec<&'a str>,
        nodes: Vec::new(),
        open: None,
        ours: &Some,
        own: None,
        r.nodes(g)?;
        rank: u128,
        return (r.bytes.0.is_empty()).then_some(Part::Judge(first, levels, statement));
        shares,
        told: &mut Told::default(),
        ty: TmId,
        }
        }
        };
    *nodes = r.nodes;
    bytes: &'a [u8],
    Data(u32, DataSig),
    Def {
    g: &Globals,
    if tag == part::JUDGE {
    Judge(Vec<DefId>, Vec<&'a str>, Statement),
    let (shares, how) = shares.unzip();
    let id = r.bytes.number()?;
    let mut r = Reader {
    let part = match tag {
    let tag = r.bytes.byte()?;
    name: &str,
    nodes: &mut Vec<TmId>,
    r.bytes.0.is_empty().then_some(part)
    r.shares.take_if(|_| tag != 1);
    Record(u32, RecordSig),
    shares: Option<(&mut Shares, [bool; 2])>,
    }
    },
    };
    };
) -> Option<Part<'a>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A part that stands alone, read into the session's own terms: its ids are the session's.
/// `shares`: for a definition, with whether it holds the body of the next, and whether it is that one.
/// None: the bytes are not one part of tag 1, 2, 3 or 5. If the session's arena has no room for its nodes, it unwinds with that limit.
pub enum Part<'a> {
pub fn read<'a>(
pub use super::read::Shares;
use antt_terms::data::DataSig;
use antt_terms::globals::Statement;
use antt_terms::Globals;
use antt_terms::record::RecordSig;
use antt_terms::syntax::{DataId, DefId, TmId};
use super::read::{Reader, Told};
use super::{Bytes, part};
}
}
