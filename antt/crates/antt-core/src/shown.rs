















                        Ok(format!("{stated}{why}, and no other check used it\n"))
                    "-- its body is not printed: with its type it has more than {most} nodes"
                    Ok(stated) if how.unused.contains(&it) => {
                    Ok(stated) | Err(stated) => Err(format!("{stated}{why}\n")),
                    }
                );
                .map(|it| it.trim_end_matches('\n').to_string() + "\n")
                .map_err(|e| comment(e.message)),
                _ => None,
                let why = format!(
                match statement(g, d, g.def(d).expect("held").ty, how.stack) {
                Tm::Con(c, _) | Tm::PathCon(c, _) => Some(ItemRef::Data(c.data)),
                Tm::DataTy(s, _) | Tm::Elim(s, _) => Some(ItemRef::Data(s.data)),
                Tm::Def(d, _) | Tm::CofSym(d) => Some(ItemRef::Def(d)),
                Tm::Lit(l) => type_of_literals(g, ts.get_lit(l).ext),
                Tm::RecordTy(r, _) => Some(ItemRef::Record(r)),
                }
            // (as `mentions_in` in the kernel's globals.rs)
            _ => session::print_items(g, &[it], how.stack)
            _ if how.hashes => Err(String::new()),
            all.push(it);
            ItemRef::Data(x) => vec![g.data_hash(x)],
            ItemRef::Def(d) => vec![g.iface_hash(d), g.body_hash(d)],
            ItemRef::Def(d) if large(d) => {
            ItemRef::Record(r) => vec![g.record_hash(r)],
            named.extend(match ts.get(t) {
            text += "-- built in\n";
            ts.each_child(t, &mut |child| todo.push(child));
            work.extend(last_first(&g.mentions(it)));
            work.push((it, true));
            }
            });
        "{text}{stated}-- it rests on {}; items that took an answer from native code: {}; axioms: {}",
        (DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
        .map_err(|limit| comment(session::not_printed(&what, limit).message))?;
        _ => def.ty,
        _ => None,
        all
        all.sort_by_key(|it| std::cmp::Reverse(g.name(it.0)));
        body.is_some_and(|it| is_large(g, d, it))
        counted(all.len().saturating_sub(1), "other item"),
        cut.extend((!how.hashes).then_some(it));
        cut.extend((!how.hashes).then_some(ItemRef::Def(d)));
        DataName::Sort(sort) => Some(ItemRef::Data(sort.data)),
        false => format!(" {{{}}}", levels.join(" ")),
        false => names.join(", "),
        false => statement(g, d, stated, how.stack),
        format!("{part}-- content hash of {name}: {}\n", all.join(" "))
        format!("{why}-- content hash of the statement of {name}: {hash}; {levels}\n")
        if after_its_mentions {
        if is_under_prim(name_of(g, it)) {
        if met.insert(t) {
        let (name, hash) = (text_name(&def.name), hash_term(ts, g, stated).to_hex());
        let all = match it {
        let all = Vec::from_iter(all.iter().flatten().map(|it| it.to_hex()));
        let body = g.def(d).and_then(|it| it.body.held());
        let its = match it {
        let levels = counted(def.level_names.len(), "level parameter");
        let mut all = Vec::from_iter(all.iter().filter(others).map(|it| (*it, false)));
        let name = text_name(name_of(g, it));
        let names = listed(the_kernels);
        let others = |it: &&ItemRef| !matches!(**it, ItemRef::Def(d) if d.0 < BUILT_IN);
        let the_kernels = BTreeSet::from_iter(mentioned.into_iter().map(|it| name_of(g, it)));
        listed(axioms)
        mentioned.extend(g.mentions_of(it));
        name_of(self, it)
        native.count(),
        return Err(comment(no.message));
        self.mentions_of(it).to_vec()
        text += &format!("-- also mentioned, and defined by the kernel: {names}\n");
        text += &or_hashes(g, (it, its), how, cut);
        text += if how.hashes { "" } else { "\n" };
        true => "none".into(),
        true => Err(String::new()),
        true => String::new(),
        unreachable!("a definition")
        }
        }
        }
        } else if met.insert(it) {
        };
        };
    (g, held): (&Globals, &All),
    (it, text): (ItemRef, Result<String, String>),
    )
    // (of a sealed `A [ψ ↦ u]`: `A`, the type of a reference)
    /// by their content hashes alone
    /// the definitions whose large bodies no other check used
    [shown, here]: [ItemRef; 2],
    all
    axioms.extend(Vec::from_iter(there.filter(|it| !axioms.contains(it))));
    cut: &mut BTreeSet<ItemRef>,
    cut: &mut BTreeSet<ItemRef>,
    fn mentions(&self, it: ItemRef) -> Vec<ItemRef> {
    fn mentions(&self, it: ItemRef) -> Vec<ItemRef>;
    fn name(&self, it: ItemRef) -> &str {
    fn name(&self, it: ItemRef) -> &str;
    for it in with_all_below(g, roots) {
    format!(
    format!("-- {}\n", one_line(&why))
    g: &Globals,
    how: &How,
    how: &How,
    if !mentioned.is_empty() {
    if let Some(no) = session::too_long_as_a_tree(g.terms(), ty, &what) {
    let (def, ts) = (g.def(d).expect("looked up"), g.terms());
    let (mut text, mut mentioned) = (String::new(), roots.to_vec());
    let (mut todo, mut met, mut named) = (vec![stated], BTreeSet::new(), Vec::new());
    let (mut work, mut met, mut all) = (last_first(roots), BTreeSet::new(), Vec::new());
    let all = with_all_below(held, &[shown]);
    let axioms = all.iter().filter(|&&it| held.has_no_proof(it));
    let both = [g.def(d).expect("held").ty, body];
    let def = g.def(d).expect("held");
    let ext = g.natives().iter().find(|it| it.0 == ext)?.1;
    let ItemRef::Def(d) = here else {
    let large = |d| {
    let last_first = |all: &[ItemRef]| {
    let levels = match levels.is_empty() {
    let levels = Vec::from_iter(def.level_names.iter().map(|it| text_name(it)));
    let most = session::MOST_NODES_AS_A_TREE;
    let mut axioms = Vec::from_iter(axioms.map(|&it| held.name(it)));
    let names = Vec::from_iter(names.into_iter().map(text_name));
    let native = all.iter().filter(|&&it| held.took_a_native_answer(it));
    let printed = match how.hashes {
    let stated = match (def.body, ts.get(def.ty)) {
    let stated = printed.unwrap_or_else(|why| {
    let text = listing(g, &named, how, cut);
    let there = there.iter().map(|&d| held.name(ItemRef::Def(DefId(d))));
    let ty = session::print_def_term(g, d, ty, stack)
    let what = format!("the statement of {}", text_name(&def.name));
    match g.lookup_data(ext.scalar()?.sort())? {
    match names.is_empty() {
    mentioned.retain(|it| matches!(*it, ItemRef::Def(d) if g.is_prelude(d)));
    Ok(format!("{}{levels} : {ty}\n", text_name(&def.name)))
    pub hashes: bool,
    pub stack: StackBudget,
    pub unused: &'a BTreeSet<ItemRef>,
    session::item_name(g, it).expect("held")
    session::nodes_as_a_tree(g.terms(), &both) > session::MOST_NODES_AS_A_TREE
    text
    text.unwrap_or_else(|part| {
    there: &[u32],
    while let Some((it, after_its_mentions)) = work.pop() {
    while let Some(t) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    });
    };
    };
    };
    };
    };
    };
) -> String {
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is printed of the kernel's items, as core text.
/// `here`: its id in `g`. `there`: the ids of the definitions below it that have no body in the proved kernel's own tables. `cut`: as for [`or_hashes`].
/// `roots` and all that they mention, directly or not, but for the kernel's own definitions. Each stands after what it mentions, and else by name.
/// A line with the name of `d`, its levels and this type; or with why not.
/// How the items are shown.
/// Items with their names and what they mention: those of a session, or those that the kernel got.
/// The names as core text writes them, or `none`.
/// The statement of `shown`, all that it mentions, directly or not, and what `shown` with its body rests on.
/// The text of [`with_all_below`], and a line that names the kernel's own definitions that it mentions, if any. `cut`: as for [`or_hashes`].
/// The text of an item if it is whole. Else what there is of it, and a line with the item's content hashes; then `cut` gets the item, unless hashes were asked for.
/// Whether `d` with this body is too large to print.
fn comment(why: String) -> String {
fn is_large(g: &Globals, d: DefId, body: TmId) -> bool {
fn or_hashes(
fn statement(g: &Globals, d: DefId, ty: TmId, stack: StackBudget) -> Result<String, String> {
fn type_of_literals(g: &Globals, ext: ExtIx) -> Option<ItemRef> {
impl Held for Globals {
pub fn listed<'a>(names: impl IntoIterator<Item = &'a str>) -> String {
pub fn listing(g: &Globals, roots: &[ItemRef], how: &How, cut: &mut BTreeSet<ItemRef>) -> String {
pub fn name_of(g: &Globals, it: ItemRef) -> &str {
pub fn show(
pub fn with_all_below(g: &dyn Held, roots: &[ItemRef]) -> Vec<ItemRef> {
pub struct How<'a> {
pub trait Held {
use antt_terms::globals::{DataName, DefBody, ItemRef};
use antt_terms::native::ExtIx;
use antt_terms::prelude::BUILT_IN;
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use antt_text::digest::{Hashed, hash_term};
use antt_text::names::{one_line, text_name};
use antt_text::session;
use crate::direct::All;
use crate::{counted, is_under_prim};
use std::collections::BTreeSet;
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
}
}
