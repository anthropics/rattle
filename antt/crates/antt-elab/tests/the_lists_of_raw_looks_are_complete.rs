// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cache is right only if every look at another declaration is recorded. `crates/antt-elab/clippy.toml` lists the functions and fields
//! that look and record nothing, so that each use has to say why it may. This test holds the lists complete
//! for five types: each reader of theirs is on a list, or here with the reason why it need not be.
//!
//! A READER is: a function of the type that takes `&self` and is marked `pub` in some form, or stands in a trait's `impl` for the type; a field
//! that is marked `pub` in some form. Of a type of another crate, plain `pub` alone counts. NOT SEEN: what is private (`Table`'s private fields
//! and functions are open to the files under `elab/`); a function that takes `&mut self` or `self`; an `impl` outside the folders named
//! below, or one that writes the type by a path or behind a `&`.
//!
//! A NEW READER fails this test. If what it hands out can reach a verdict, an elaborated term or the bytes of a saved file, put it on
//! `clippy.toml`'s list. Put it in [`HARMLESS`] only if you can say why nothing that is saved can go by it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The types whose readers are listed: the name, the path that `clippy.toml` writes before a reader's name, the folders or files, under the folder
/// of crates, in which the type's declaration and its `impl` blocks stand, and a number of functions that read below which the type must have
/// moved.
const TYPES: &[(&str, &str, &[&str], usize)] = &[
    (
        "Globals",
        "antt_terms::globals::Globals",
        &["antt-terms/src", "antt-text/src"],
        11,
    ),
    (
        "Table",
        "antt_elab::elab::Table",
        &["antt-elab/src/elab"],
        11,
    ),
    (
        "Shared",
        "antt_elab::elab::Shared",
        &["antt-elab/src/elab/mod.rs", "antt-elab/src/elab/hand.rs"],
        0,
    ),
    (
        "GlobalTable",
        "antt_elab::scope::tables::GlobalTable",
        &["antt-elab/src"],
        3,
    ),
    (
        "ModuleExports",
        "antt_elab::scope::exports::ModuleExports",
        &["antt-elab/src"],
        4,
    ),
];

/// The readers that are on no list: the type, the function or field, and why nothing that is saved can go by it.
const HARMLESS: &[(&str, &str, &str)] = &[
    ("Globals", "seconded", "it counts checks"),
    ("Globals", "shown", "it reads no item"),
    (
        "Globals",
        "fault_of_data",
        "its reads travel in the refusal",
    ),
    (
        "Globals",
        "fault_of_record",
        "its reads travel in the refusal",
    ),
    ("Table", "this_load_is_whole", "it counts a load"),
    (
        "Table",
        "file_of",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
    ),
    ("Table", "a_shelf_is_damaged", "a yes gives the check up"),
    ("Table", "came_whole", "a no gives the check up"),
    (
        "Table",
        "in_a_trial",
        "it bounds the prints of a trial run, of which the words of a refused declaration's help alone are kept",
    ),
    (
        "Table",
        "this_load",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
    ),
    (
        "Table",
        "is_coming",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
    ),
    (
        "Table",
        "came_since",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "anything_came_since",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "whose",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    ("Table", "has_listed_all_since", "it answers nothing"),
    ("Table", "the_build_has", "it answers nothing"),
    ("Table", "is_anothers", "as `whose`"),
    ("Table", "by_need_if_any", "as `by_need`"),
    ("Table", "refused_bodies_mut", "as `refused_bodies`"),
    (
        "Table",
        "a_row_was_missed",
        "a yes makes the check start over",
    ),
    (
        "Table",
        "a_load_is_unpublished",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
    ),
    (
        "Table",
        "all_is_published",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
    ),
    ("Table", "at", "where rows lie, and nothing of any row"),
    (
        "Table",
        "is_in_parts",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "reading_is_over",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "names_below_are_indexed",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "items_so_far",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "definitions_since",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "version",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "tells",
        "it hands the index of functions by cases the numbers of what has settled: whoever asks the index is listed",
    ),
    (
        "Table",
        "common",
        "what the threads share: its fields are private, and read through the table's functions",
    ),
    (
        "Table",
        "holes_of_the_group",
        "the places and names of the holes in the text of the top-level group that is being admitted: the group's own text, which is in its key; it says nothing of another declaration",
    ),
    (
        "Table",
        "refused_bodies",
        "names for the reports' depends_on_refused, which is settled anew in every run, and for the words of refusals, which are kept under all that their module reaches",
    ),
    (
        "Shared",
        "reaches_a_hole",
        "it only spares a refusal the search for a definition with holes where there is none to find. Whoever names one lists that read; a refused group leaves no record, and refusals are kept under all that their module reaches",
    ),
    (
        "GlobalTable",
        "file_of",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
    ),
    (
        "GlobalTable",
        "len",
        "how many rows there are: only `rewind` goes by it, which takes out again what a scope check that elaborates nothing has entered",
    ),
    (
        "ModuleExports",
        "module",
        "the module's name: a checked file has a line, by name, for each module that its check looked at",
    ),
    (
        "ModuleExports",
        "whole",
        "which of the two views it is: that goes by the two modules' names (seen_whole_from)",
    ),
    (
        "ModuleExports",
        "file",
        "which file of this run the table was read as. What goes by it (whose file a row is of, which files a filled module may cite) is settled by which modules are imported, and those a checked file states",
    ),
    (
        "ModuleExports",
        "outside",
        "it makes the other view of the table: a table again, whose fields are listed",
    ),
    (
        "ModuleExports",
        "at",
        "it makes a view of the table at levels that the caller gives: a table again",
    ),
    ("ModuleExports", "kept_at", "the same, kept"),
    (
        "ModuleExports",
        "wants_its_terms",
        "it says where this view was taken, which the asker's own walk has made",
    ),
    ("ModuleExports", "block_in", "a part of the table's name"),
    ("ModuleExports", "home", "the same"),
    ("ModuleExports", "block_path", "the same"),
    (
        "ModuleExports",
        "block",
        "the other view of a block whose row the asker holds: a table again",
    ),
    ("ModuleExports", "block_or_its_lack", "the same"),
    ("ModuleExports", "block_for_a_row", "the same"),
    (
        "ModuleExports",
        "behind_rows",
        "tables again, for the loop that opens modules",
    ),
    (
        "ModuleExports",
        "waits",
        "what has been loaded, which no answer goes by",
    ),
    ("ModuleExports", "has_late_rows", "the same"),
    (
        "ModuleExports",
        "waits_for",
        "asked where the spelling is written down, or for a refusal's words alone",
    ),
    (
        "ModuleExports",
        "blocks",
        "tables again, for whoever writes the module's file, its part, or what it answers for",
    ),
    ("ModuleExports", "and_its_blocks", "the same"),
    (
        "ModuleExports",
        "passed_on_once",
        "for Scoper::passed_on alone: a file whose report asks of an entry is held to what these tables say of the name",
    ),
    (
        "ModuleExports",
        "taken_at",
        "what a line of the reader's own says, or a row that the reader holds: what is written down of that row's spelling has it",
    ),
    (
        "ModuleExports",
        "takes_the_module_at",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels at which it takes its module, and how many the table's module takes",
    ),
    (
        "ModuleExports",
        "takes_in_all",
        "it is asked for a row in hand, or for a hash: what is written down of each spelling has both answers",
    ),
    (
        "ModuleExports",
        "passes",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels that it passes, and how many the table's module takes",
    ),
    (
        "Globals",
        "prelude",
        "the handles of the kernel's own prelude, which is the build's: a saved file states the build",
    ),
    (
        "Globals",
        "duplicate_held_by",
        "it words a refusal from what the caller tells it, and reads nothing",
    ),
    (
        "Globals",
        "terms",
        "the arena of terms: to read an admitted term out of it takes the term's id, which only a listed reader hands out",
    ),
    (
        "Globals",
        "next_is",
        "it hands nothing out: it sets the id of the next item",
    ),
    (
        "Globals",
        "publishes_at_once",
        "whether a group is open or a promise taken up: it says only who gives a load's clusters to the kernel",
    ),
    (
        "Globals",
        "load_in_flight",
        "whether a load is being checked just now: nothing is elaborated by it",
    ),
    (
        "Globals",
        "limits",
        "the session's limits. Steps, bytes and nodes are in every key of the cache. The stack's budget is in none: it is asked only in order to refuse, or beside a call of `limit_felt` (`Seen::stack`), and neither what is refused nor a group that felt a limit is saved",
    ),
    (
        "Globals",
        "iface_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "body_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "data_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "record_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "def_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "sort_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "con_key",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "record_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "ext_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "home",
        "where an item's name ends its module's, by its id: it goes with which item it is",
    ),
    ("Table", "get", "the watch notes what it hands out"),
    (
        "Table",
        "whether_it_waits_or_not",
        "the watch notes what it hands out",
    ),
    (
        "Table",
        "waiting",
        "the rest of a row that waits for its kernel item: the number comes of the row, which the watch noted when it was handed out",
    ),
    (
        "Table",
        "waiting_from",
        "the rows that wait, from a count on: the loader asks it when it has opened a file, for the rows that the opening added",
    ),
    (
        "Table",
        "waiting_so_far",
        "how many rows have waited: a count, for `waiting_from`",
    ),
    (
        "Table",
        "its_hash_is",
        "it hands nothing out: it sets the hash of a row that waits to what the row's file shows",
    ),
    (
        "Table",
        "some_sets_wait",
        "it says whether there may be something to load",
    ),
    (
        "Table",
        "sets_that_wait",
        "it says what is to be loaded: whoever goes on to read a set's members records that",
    ),
    (
        "Table",
        "looks_up_the_members",
        "it completes a row as its file has it; a refusal makes the check start over",
    ),
    (
        "Table",
        "begin_a_run",
        "it hands nothing out: from then on a look at a row that waits is noted",
    ),
    (
        "Table",
        "asked_around",
        "names of which the module in hand has asked: the checked file's `written` lines are made of them, and it is held to those",
    ),
    (
        "Table",
        "asked_of_the_unopened",
        "a module that is still shut and in which a name was looked up. If there is one the check starts over, and nothing of the module in hand is saved",
    ),
    (
        "Table",
        "end_the_run",
        "the items that a group's run came upon before they had entered. If there is one the check starts over, and nothing of the run is saved",
    ),
    (
        "Table",
        "was_not_found",
        "it hands nothing out: it notes that an item was looked up by name before it had entered, after which the check starts over",
    ),
    (
        "Table",
        "others_came",
        "it hands nothing out: it sets from where the module's own definitions are counted",
    ),
    (
        "Table",
        "by_need",
        "the directories of the cached modules that were opened by need, and which of their items have entered. It is asked between groups, for what is to enter; by `Table::name_taken`, which is listed; and for whose a name is, which goes by the name",
    ),
    (
        "Table",
        "native_warnings",
        "what the session warned of when it bound its native extensions: made from the built-in modules alone, before any module is checked, and read only by whoever shows it",
    ),
    (
        "Shared",
        "built_in_from_cache",
        "which built-in modules came from the cache: read only by whoever reports what the run rests on",
    ),
    (
        "Shared",
        "native_children",
        "names that the enabled native extensions list: they go by the build, and only an item of such a child is asked about, whose extension the file or one that it imports states",
    ),
    (
        "Table",
        "bound_in_the_group",
        "which variables the group in hand binds: that follows from the group's own text and the telescopes of the blocks around it, which are in its record's key",
    ),
    ("Table", "the_group_binds", "as bound_in_the_group"),
    (
        "Table",
        "is_a_block",
        "it decides which ways the header gives, and whoever writes a name by them records that with its answer (Recorder::written)",
    ),
    (
        "Table",
        "as_asked",
        "it says under which name the way to an item is asked and kept: whether the item is a member of a type goes with which item it is, the read that keeps the answer has that name, and it holds only if the name would be the same now",
    ),
    (
        "Table",
        "keeps_from_here",
        "it goes by a row that its caller has looked at, by the group's place, which is in its key, and by the ways to write the name, which whoever prints it records (Recorder::written)",
    ),
    (
        "Table",
        "hidden_by_a_variable",
        "which of the header's spellings a variable's name hides: it is handed to `group_binds`, and whoever then asks what the header brings records the question with the answer that this makes (as whoever asks how an item is written records what `Ways::less` has left: a `Brought` read)",
    ),
    (
        "Table",
        "telescopes",
        "the caller records each look through the `note` that it hands in",
