// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unit tests of the front end's phases.

mod a_blank_left_open;
mod a_hosts_handle;
mod a_lying_table_of_calls;
mod abstract_nf;
mod advice;
mod afar;
mod apart;
mod applied_modules;
mod ascription_as_a_let;
mod assumption;
mod at_a_dimension;
mod attack_priv;
mod axioms;
mod below;
mod blanks_bound_once;
mod blanks_shown;
mod block_use;
mod blocks_cache;
mod blocks_header;
mod blocks_made;
mod blocks_parts;
mod blocks_prints;
mod blocks_scope;
mod blocks_words;
mod build;
mod built_items;
mod by_need;
mod call_task;
mod carried;
mod cc;
mod cells;
mod chains;
mod checked_file;
mod clauses_checked;
pub(crate) mod clauses_depth;
mod closing;
mod computed_goals;
mod content_hash;
mod core_normal_forms;
mod core_refusals;
mod cubical_through_the_builder;
mod cut_texts;
mod deep;
mod derived;
mod determined;
mod display_counts_nothing;
mod dropped_text;
mod edits;
mod elab;
mod elim_as_written;
mod entry;
mod extent;
mod faults;
mod filled;
mod fillings;
mod fixity;
mod from_use;
mod generated_names;
mod goals_at_a_limit;
mod goals_of_a_nest;
mod growth;
mod grw;
mod habits;
mod handed_to_threads;
mod header;
mod hidden_in_a_call;
mod hlevel;
mod holes;
mod ide;
mod identity;
mod implicits;
mod instance_binders;
mod instances;
mod interfaces;
#[path = "../../tests/common/internal.rs"]
mod internal;
mod keeps_imports;
mod kept_as_put;
mod kernel_refusals;
mod kinds;
mod last_comparison;
mod late_names;
mod layout;
mod lets_in_goals;
mod level_bounds;
mod levels_at_holes;
mod levels_from_a_host;
mod lex;
mod like_a_constructor;
mod long_forms_through_a_let;
mod lower;
mod matches_refusals;
mod matches_words;
mod matches_words_of_texts;
mod matter;
mod matter_cubical;
mod matter_decl;
mod matter_elim;
mod matter_fixity;
mod matter_front;
mod matter_late;
mod matter_matches;
mod matter_scope;
mod matter_session;
mod matter_small;
mod matter_syntax;
mod matter_tactic;
mod matter_term;
mod message;
mod metas;
mod modules;
mod mounts;
mod names;
mod names_asked;
mod narrowing;
mod native_children;
mod native_key;
mod native_warnings;
mod newcomer;
mod numbered_fields;
mod obligations_text;
mod on_trust;
mod open_by_type;
mod opened_fields;
mod parse;
mod pattern_abbrev;
mod pattern_at_an_open_type;
mod patterns_read;
mod place;
mod plugin;
mod plugin_looks;
mod plugin_tree;
mod plugin_uses;
mod prim_path;
mod print;
mod printed_beside_a_check;
mod printed_blanks;
mod prints_by_need;
mod progress;
mod prose;
mod qualified_operators;
mod read_again;
mod read_back_whole;
mod record_update;
mod records_shown_as_variables;
mod refused;
mod reify;
mod rows_of_calls;
mod ruleset;
mod rw;
mod rw_list;
mod scope;
mod search;
mod search_bundles;
mod search_closure;
mod search_congruence;
mod search_empty_type;
mod search_every_premise;
mod search_forward;
mod search_parts;
mod search_rewriting;
mod search_set_cost;
#[path = "../../tests/common/sexp.rs"]
mod sexp;
mod shapes;
mod shared_read_back;
mod shown;
mod shown_by_the_stated_lines;
mod shown_calls;
mod simp;
mod simp_iff;
mod skipped_for_anothers_sake;
mod smoke;
mod standing;
mod stretches;
mod supposed_lines;
mod system_as_a_type;
mod tactics;
mod term_names;
mod terms_as_data;
mod terms_that_wait;
mod the_builder_against_a_text;
mod the_elaborators_own_work;
mod the_universe_a_solution_owes;
mod the_walk;
mod tickets;
#[path = "../../../antt/tests/common/tree.rs"]
mod tree;
mod twin;
mod twin_prints;
mod unfold_in;
mod unfolding_blocks;
mod unfolding_help;
mod unify;
mod unlike;
mod unused;
mod visibility;
mod words;

use crate::session::hooks::{LIES, Lies};

impl crate::session::Checked {
    /// [`crate::session::Checked::type_of`] for tests whose types are shallow: it probes no stack, and
    /// gives `None` for a name that nothing admitted bears.
    pub(crate) fn ty(&self, name: &str) -> Option<String> {
        (self.type_of(name, antt_terms::StackBudget::UNLIMITED)).ok()
    }
}

/// With the blanks `?7` and `?ℓ7` numbered from 0 as they first appear: no rule says which number a blank has.
pub(crate) fn renumbered(said: &str) -> String {
    let (mut out, mut met, mut rest) = (String::new(), Vec::new(), said);
    while let Some((before, after)) = rest.split_once('?') {
        let level = if after.starts_with('ℓ') { "ℓ" } else { "" };
        let digits = after[level.len()..]
            .chars()
            .take_while(char::is_ascii_digit)
            .count();
        let (name, more) = after.split_at(level.len() + digits);
        out += before;
        if digits == 0 {
            out += &format!("?{name}");
        } else {
            met.extend((!met.contains(&name)).then_some(name));
            out += &format!(
                "?{level}{}",
                met.iter().position(|it| *it == name).expect("met")
            );
        }
        rest = more;
    }
    out + rest
}

/// Test hook: a run of `feels_the_bytes` counts as stopped by every byte budget below the default, and one of `feels_the_stack` or `feels_the_steps` as stopped at that limit under every step limit below the default.
pub(crate) fn feels(
    name: &str,
    limits: antt_terms::store::Limits,
) -> Option<crate::elab::error::Limit> {
    use crate::elab::error::Limit;
    use antt_terms::store::Limits;
    match name {
        "feels_the_bytes" if limits.max_bytes < Limits::DEFAULT_MAX_BYTES => Some(Limit::Bytes),
        "feels_the_stack" if limits.max_steps < Limits::DEFAULT_MAX_STEPS => Some(Limit::Stack),
        "feels_the_steps" if limits.max_steps < Limits::DEFAULT_MAX_STEPS => Some(Limit::Steps),
        _ => None,
    }
}

/// Where the two records of what was judged lie in the cache directory `dir` (`crate::judged`): that of the runs without `--allow-holes`, and that of the runs under it.
/// Neither is a module's file.
pub(crate) fn records_in(dir: &std::path::Path) -> [std::path::PathBuf; 2] {
    [crate::judged::Of::Plain, crate::judged::Of::WithHoles].map(|of| dir.join(of.file()))
}

/// Removes the records of what was judged from the cache directory `dir`, both of them ([`records_in`]): a run under `--allow-holes` goes by either. For a test of the road behind the
/// record: how a checked file is judged by its reads, found out as damaged, left unopened, or loaded by need. With a record, a root that reaches nothing that has changed is not visited, so the
/// next run would not come to what such a test is about.
pub(crate) fn without_the_record(dir: &std::path::Path) {
    for record in records_in(dir) {
        let _ = std::fs::remove_file(record);
    }
}

/// Makes `run`, a check over a cache directory, twice: over `dir`, which keeps its record of what was judged; and over a copy of `dir` as it lay before that, of the same name with
/// `-behind` after it, from which the record is removed ([`without_the_record`]), so that every module is visited and its checked file is judged. The two must give the same, which is
/// handed back. For a test that holds what a run says of a module's checked file after this or that edit.
pub(crate) fn on_both_roads<R: PartialEq + std::fmt::Debug>(
    dir: &std::path::Path,
    run: impl Fn(std::path::PathBuf) -> R,
) -> R {
    let mut behind = dir.as_os_str().to_owned();
    behind.push("-behind");
    let behind = std::path::PathBuf::from(behind);
    let _ = std::fs::remove_dir_all(&behind);
    if dir.is_dir() {
        edits::copy_dir(dir, &behind);
    }
    without_the_record(&behind);
    let with_the_record = run(dir.to_path_buf());
    assert_eq!(
        run(behind),
        with_the_record,
        "without the record of what was judged, and with it"
    );
    with_the_record
}

/// Two definitions, of which the kernel is handed the second for the first while a [`TheDoorLies`] lives.
macro_rules! honest_and_liar {
    () => {
        "abbrev honest {ℓ} : {B : Type ℓ} → B → B → B\nhonest x y = x\n\nabbrev liar {ℓ} : {B : Type ℓ} → B → B → B\nliar x y = y\n\n"
    };
