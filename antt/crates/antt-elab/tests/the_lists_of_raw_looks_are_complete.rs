













                                .map_or(a, |l| l.split_once(' ').map_or("", |(_, a)| a))
                                .starts_with("self"),
                            functions.insert(name_at_the_start(f));
                            None => args.starts_with("self: &") && !args.starts_with("self: &mut"),
                            Some(a) => (a.strip_prefix('\''))
                        // (past the function's own parameters, whose bounds may hold a parenthesis)
                        if by_ref {
                        let args = args.split_once('(').map_or("", |(_, a)| a).trim_start();
                        let args = past_parameters(&head[name_at_the_start(f).len()..]);
                        let by_ref = match args.strip_prefix('&') {
                        let head = format!("{f} {}", lines.get(i + 1).unwrap_or(&""));
                        }
                        };
                    "{}: `{line}`: this test wants the block's brace on this line",
                    .filter(|r| !listed.contains(*r) && !harmless.contains(*r))
                    .map(named),
                    .trim_start_matches("const ")
                    .trim_start_matches("unsafe ");
                    // (the receiver stands on the line of the name or on the next)
                    _ => visible(l).filter(|_| ours || l.starts_with("    pub ")),
                    _ => {}
                    file.display()
                    None if kind == Opens::TheType => drop(fields.insert(name_at_the_start(rest))),
                    Opens::OfATrait => l.strip_prefix("    ").filter(|r| r.starts_with("fn ")),
                    return &text[open..open + i];
                    Some(f) if kind != Opens::TheType => {
                    }
                (there.iter())
                )
                continue;
                depth -= 1;
                if depth == 0 {
                let rest = match kind {
                let rest = rest
                let Some(rest) = rest else { continue };
                match rest.strip_prefix("fn ") {
                panic!(
                }
                }
                };
            "\n{}",
            "{ty}: only {} functions that read were found: has the type moved?",
            '<' => depth += 1,
            '>' if !rest[..i].ends_with('-') => depth -= 1,
            '{' => depth += 1,
            '}' => {
            );
            .collect();
            .is_some_and(|r| r.starts_with(" {") || r.starts_with('<') || r.starts_with(" where"))
            .map(|(i, _)| (i + 1, text[i + 1..].lines().next().unwrap_or("")))
            .map(|h| h.1.to_string())
            .match_indices('\n')
            _ => None,
            _ => {}
            _ => {}
            _ if is_ty(rest) => Some(Opens::Inherent),
            for (i, l) in lines.iter().enumerate() {
            gone.extend(listed.difference(there).map(named));
            into.push(at);
            let lines: Vec<&str> = block(&text, at + open).lines().collect();
            let open = line.find('{').unwrap_or_else(|| {
            let Some(kind) = opens(line, ty) else {
            return if c == '>' { &rest[i + 1..] } else { rest };
            Some((_, of)) if is_ty(of) => Some(Opens::OfATrait),
            sources(&at, into);
            std::fs::read_to_string(&file).expect("a source file")
            there[0].len()
            there[0].len() >= *at_least,
            twice.extend(listed.intersection(&harmless).map(named));
            unlisted.extend(
            }
            }
            });
            };
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
        "a count that only a build for tests has, of how many rows two walks have visited: nothing of any row",
        "a definition's place in its text, by which files and prints list what came into the kernel out of turn",
        "a memo of hashes that are made of the cache's own hashes, for the writer and the loader of parts: the cache's own",
        "a module that is still shut and in which a name was looked up. If there is one the check starts over, and nothing of the module in hand is saved",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
        "a switch of the crate's own tests, which is there in a test build alone: it says nothing of any declaration",
        "a switch of the run, set from its options before any module comes in: it says nothing of any declaration",
        "a tactic's code, by a number that only the tactic's row holds: the row's hash holds what stands for the code",
        "a yes makes the check start over",
        "a_load_is_unpublished",
        "a_row_was_missed",
        "all_is_published",
        "an assertion, which hands nothing out",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
        "an option of the session, a list of items' names with places: it is in a record's key",
        "an option of the session, and a group of which types are recorded leaves no record",
        "an option of the session, and a group of which types are recorded leaves no record",
        "an option of the session, and a group of which types are recorded leaves no record",
        "an option of the session, which goes by a definition's name: whether it is on is in a record's key",
        "an option of the session, which goes by an item's name alone: whether it is on is in a record's key",
        "an option of the session: whether it is on is in a record's key",
        "antt_elab::elab::Shared",
        "antt_elab::elab::Table",
        "antt_elab::scope::exports::ModuleExports",
        "antt_elab::scope::tables::GlobalTable",
        "antt_terms::globals::Globals",
        "anything_came_since",
        "as_asked",
        "as_it_stood",
        "asked where the spelling is written down, or for a refusal's words alone",
        "asked_around",
        "asked_of_the_unopened",
        "at",
        "begin_a_run",
        "behind_rows",
        "block",
        "blocks",
        "body_hash",
        "bound_in_the_group",
        "built_in_from_cache",
        "by_need",
        "came_since",
        "common",
        "computed_types",
        "con_key",
        "data_hash",
        "def_name",
        "definitions_since",
        "deref",
        "digests",
        "duplicate_held_by",
        "end_the_run",
        "ext_name",
        "fault_of_data",
        "fault_of_record",
        "file",
        "file_of",
        "file_of",
        "fixity_of",
        "folds",
        "for Scoper::passed_on alone: a file whose report asks of an entry is held to what these tables say of the name",
        "gave_way",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "Globals",
        "GlobalTable",
        "GlobalTable",
        "GlobalTable",
        "go_to_place",
        "had_come",
        "has_by_now",
        "has_missed",
        "hashes",
        "hashes_ahead",
        "heads",
        "hidden_by_a_variable",
        "holes_of_the_group",
        "home",
        "home",
        "how far the table goes, and nothing of any row",
        "how far the table goes: a place in it, and nothing of any row",
        "how far the walk through the module has come: a count, and nothing of any row",
        "how many definitions the module in hand has brought so far, as a number for the next: that follows from the module's own text above the group, and the order of two definitions that conversion went by is a read of its own",
        "how many groups of the module stand above the one in hand: a number for its definitions, of which only the order counts, and that is a read",
        "how many rows have waited: a count, for `waiting_from`",
        "how many rows there are: only `rewind` goes by it, which takes out again what a scope check that elaborates nothing has entered",
        "how the module in hand writes names: its own header's. Each question that the display puts to it leaves a read, but for Seen::prefix and Seen::short, whose docs say why they list none",
        "iface_hash",
        "implicits_shown",
        "in_a_trial",
        "is_a_block",
        "is_coming",
        "is_in_parts",
        "it bounds the prints of a trial run, of which the words of a refused declaration's help alone are kept",
        "it completes a row as its file has it; a refusal makes the check start over",
        "it copies which definitions are derived for a data type into the scope checker's table, where they are read through `scope::Looks`, which marks the type's row; it hands out only what that table held before",
        "it decides whether an answer is kept, not what it is",
        "it decides which ways the header gives, and whoever writes a name by them records that with its answer (Recorder::written)",
        "it gives any thread the cache's hashes, which decide no elaboration; its view of the items, `Ahead::items`, is on clippy.toml's list",
        "it goes by a row that its caller has looked at, by the group's place, which is in its key, and by the ways to write the name, which whoever prints it records (Recorder::written)",
        "it hands nothing out: from then on a look at a row that waits is noted",
        "it hands nothing out: it adds to that list",
        "it hands nothing out: it counts the group",
        "it hands nothing out: it notes that an item was looked up by name before it had entered, after which the check starts over",
        "it hands nothing out: it puts that list back",
        "it hands nothing out: it sets from where a group's definitions are numbered",
        "it hands nothing out: it sets from where the module's own definitions are counted",
        "it hands nothing out: it sets the hash of a row that waits to what the row's file shows",
        "it hands nothing out: it sets the id of the next item",
        "it hands the index of functions by cases the numbers of what has settled: whoever asks the index is listed",
        "it is asked for a row in hand, or for a hash: what is written down of each spelling has both answers",
        "it is asked of a list that is private to the table, by the table's listed readers",
        "it is asked of a list that is private to the table, by the table's listed readers",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels at which it takes its module, and how many the table's module takes",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels that it passes, and how many the table's module takes",
        "it keeps a count of the module's own definitions, and hands out nothing",
        "it makes a view of the table at levels that the caller gives: a table again",
        "it makes the other view of the table: a table again, whose fields are listed",
        "it notes how far the kernel's table of definitions goes, and tells the kernel a number: it hands out nothing",
        "it only spares a refusal the search for a definition with holes where there is none to find. Whoever names one lists that read; a refused group leaves no record, and refusals are kept under all that their module reaches",
        "it says under which name the way to an item is asked and kept: whether the item is a member of a type goes with which item it is, the read that keeps the answer has that name, and it holds only if the name would be the same now",
        "it says what is to be loaded: whoever goes on to read a set's members records that",
        "it says where this view was taken, which the asker's own walk has made",
        "it says whether there may be something to load",
        "it starts the watch, and reads no row",
        "it tells the kernel a number, and hands nothing out",
        "it tells the kernel a number, and hands nothing out",
        "it tells the watch's number, and reads no row",
        "it words a refusal from what the caller tells it, and reads nothing",
        "items_so_far",
        "its one caller outside the table, Seen::with_a_use_line, lists the answer as a question to header_says",
        "its reads travel in the refusal",
        "its reads travel in the refusal",
        "its_hash_is",
        "its_item_is_in_view",
        "keeps_from_here",
        "keeps_loaded_signatures",
        "len",
        "len",
        "limits",
        "listed_by_now",
        "load_in_flight",
        "looks_at",
        "looks_up_the_members",
        "mark",
        "module",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "ModuleExports",
        "named_by_a_row_that_is_private_elsewhere",
        "names for the reports' depends_on_refused, which is settled anew in every run, and for the words of refusals, which are kept under all that their module reaches",
        "names of which the module in hand has asked: the checked file's `written` lines are made of them, and it is held to those",
        "names that the enabled native extensions list: they go by the build, and only an item of such a child is asked about, whose extension the file or one that it imports states",
        "names_below_are_indexed",
        "names_by_now",
        "native_children",
        "native_warnings",
        "next_is",
        "next_place",
        "no_call_shown",
        "normal_form_of",
        "number_definitions",
        "number_on_a_hand",
        "number_the_next",
        "number_the_promised",
        "numbers_by_place",
        "others_came",
        "out_of_turn",
        "outside",
        "own_name_begins",
        "parts_of_the_goal",
        "passed_on_once",
        "passes",
        "place",
        "prelude",
        "prim",
        "promised_looks",
        "promised_looks_are",
        "publishes_at_once",
        "reaches_a_hole",
        "reading_is_over",
        "record_hash",
        "record_name",
        "refused_bodies",
        "rests",
        "rows_walked_by_place",
        "rows_watched",
        "rows_watched_aside",
        "sets_that_wait",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "Shared",
        "some_sets_wait",
        "sort_name",
        "stamp",
        "stays",
        "supposed",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "Table",
        "tables again, for the loop that opens modules",
        "tables again, for whoever writes the module's file, its part, or what it answers for",
        "tactic",
        "tactic_identity",
        "taken_at",
        "takes_in_all",
        "takes_the_module_at",
        "telescopes",
        "tell_what_is_derived",
        "tells",
        "terms",
        "the arena of terms: to read an admitted term out of it takes the term's id, which only a listed reader hands out",
        "the caller records each look through the `note` that it hands in",
        "the caller records the look through the `note` that it hands in",
        "the caller records the look through the `note` that it hands in",
        "the caller records the read through the `note` that it hands in",
        "the directories of the cached modules that were opened by need, and which of their items have entered. It is asked between groups, for what is to enter; by `Table::name_taken`, which is listed; and for whose a name is, which goes by the name",
        "the handles of the kernel's own prelude, which is the build's: a saved file states the build",
        "the handles of the prelude's names, which is the build's: a saved file states the build",
        "the hashes of which reads are made: the cache's own",
        "the items that a group's run came upon before they had entered. If there is one the check starts over, and nothing of the run is saved",
        "the module's name: a checked file has a line, by name, for each module that its check looked at",
        "the other view of a block whose row the asker holds: a table again",
        "the places and names of the holes in the text of the top-level group that is being admitted: the group's own text, which is in its key; it says nothing of another declaration",
        "the rest of a row that waits for its kernel item: the number comes of the row, which the watch noted when it was handed out",
        "the row that the caller holds, or its form before it was settled: the caller is a listed reader, or the watch notes the look",
        "the rows that wait, from a count on: the loader asks it when it has opened a file, for the rows that the opening added",
        "the session's limits. Steps, bytes and nodes are in every key of the cache. The stack's budget is in none: it is asked only in order to refuse, or beside a call of `limit_felt` (`Seen::stack`), and neither what is refused nor a group that felt a limit is saved",
        "the watch notes what it hands out",
        "these are both on a list of crates/antt-elab/clippy.toml and in this test's HARMLESS: take each out of one:\n{twice:#?}"
        "these are listed in crates/antt-elab/clippy.toml or in this test's HARMLESS, and this test finds no such reader. If the function or field is gone, or is no longer `pub`, take it off. If it is still there, this test has misread the source (a lone brace in a string or a comment ends a block early): mend the test, and leave the lists alone:\n{gone:#?}"
        "these can read another declaration and record nothing for the cache, and they are on no list. Add each to the list of functions or of fields in crates/antt-elab/clippy.toml; or, if nothing that is saved can go by it, to HARMLESS in this test, with the reason:\n{unlisted:#?}"
        "this_load",
        "types_within",
        "version",
        "waiting",
        "waiting_from",
        "waiting_so_far",
        "waits",
        "waits_for",
        "wants_its_terms",
        "was_not_found",
        "watch_over_others",
        "watch_rows",
        "what a line of the reader's own says, or a row that the reader holds: what is written down of that row's spelling has it",
        "what has been loaded, which no answer goes by",
        "what stands for a tactic's code in its row's hash: the cache's own",
        "what the group's own prints have taken so far: each went by questions that are listed",
        "what the session warned of when it bound its native extensions: made from the built-in modules alone, before any module is checked, and read only by whoever shows it",
        "what the threads share of the table: its fields are listed, as `Shared`'s",
        "what the threads share: its fields are private, and read through the table's functions",
        "what_came_stays",
        "where an item's name ends its module's, by its id: it goes with which item it is",
        "where rows lie, and nothing of any row",
        "where rows lie, and nothing of any row",
        "where rows lie, and nothing of any row",
        "where the hashes are kept of which reads are made: the cache's own",
        "whether a group is open or a promise taken up: it says only who gives a load's clusters to the kernel",
        "whether a load is being checked just now: nothing is elaborated by it",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
        "whether a module is in hand: nothing of any declaration",
        "whether an id that a listed reader has found was there at the group's place: it makes that reader's answer the one that a single thread gets",
        "whether an id that a listed reader has found was there at the group's place: it makes that reader's answer the one that a single thread gets",
        "whether the run came upon something that had not entered. If so the check starts over, and nothing of the run is saved",
        "whether_it_waits_or_not",
        "which built-in modules came from the cache: read only by whoever reports what the run rests on",
        "which file of this run the table was read as. What goes by it (whose file a row is of, which files a filled module may cite) is settled by which modules are imported, and those a checked file states",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
        "which of the header's spellings a variable's name hides: it is handed to `group_binds`, and whoever then asks what the header brings records the question with the answer that this makes (as whoever asks how an item is written records what `Ways::less` has left: a `Brought` read)",
        "which of the two views it is: that goes by the two modules' names (seen_whole_from)",
        "which promised rows were looked at: by it a run is kept, or made again when the rows are settled",
        "which rows the watch noted apart, to make reads of them: the cache's own",
        "which rows the watch noted, for the check that each of them has a read: the cache's own",
        "which variables the group in hand binds: that follows from the group's own text and the telescopes of the blocks around it, which are in its record's key",
        "whole",
        "whose",
        &["antt-elab/src"],
        &["antt-elab/src"],
        &["antt-elab/src/elab"],
        &["antt-elab/src/elab/mod.rs", "antt-elab/src/elab/hand.rs"],
        &["antt-terms/src", "antt-text/src"],
        (r.strip_prefix(ty))
        );
        );
        .collect()
        .collect()
        .expect("the folder of crates");
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| Some(name_at_the_start(l.split_once(&before)?.1)))
        .is_some_and(|r| name_at_the_start(r) == ty && line.ends_with('{'))
        .parent()
        .skip_while(|l| !l.starts_with(&format!("{list} = [")))
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .take_while(|l| *l != "]")
        .then_some(Opens::TheType)
        .unwrap_or_else(|e| panic!("{}: {e}", under.display())))
        0,
        11,
        11,
        3,
        4,
        assert!(
        for (at, line) in text
        for (there, listed) in there.iter().zip(&lists) {
        gone.extend(harmless.difference(&all).map(named));
        gone.is_empty(),
        if at.is_dir() {
        if depth == 0 {
        let all: BTreeSet<String> = there[0].union(&there[1]).cloned().collect();
        let folders: Vec<PathBuf> = folders.iter().map(|f| crates.join(f)).collect();
        let harmless: BTreeSet<String> = (HARMLESS.iter().filter(|h| h.0 == *ty))
        let lists = ["disallowed-methods", "disallowed-fields"].map(|l| listed(&lists, l, path));
        let named = |r: &String| format!("{ty}::{r}");
        let ours = folders.iter().all(|f| f.starts_with("antt-elab/"));
        let rest = past_parameters(rest).trim_start();
        let text = format!(
        let there = readers(ty, &folders, ours);
        match c {
        match c {
        None => rest.strip_prefix(' '),
        return into.push(under.to_path_buf());
        return match rest.split_once(" for ") {
        Some(more) => more.split_once(") ").map(|(_, rest)| rest),
        sources(folder, &mut files);
        twice.is_empty(),
        unlisted.is_empty(),
        {
        }
        }
        }
        }
        }
        }
        } else if at.extension().is_some_and(|x| x == "rs") {
        };
    ""
    &text[open..]
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("Globals", "seconded", "it counts checks"),
    ("Globals", "shown", "it reads no item"),
    ("ModuleExports", "and_its_blocks", "the same"),
    ("ModuleExports", "block_for_a_row", "the same"),
    ("ModuleExports", "block_in", "a part of the table's name"),
    ("ModuleExports", "block_or_its_lack", "the same"),
    ("ModuleExports", "block_path", "the same"),
    ("ModuleExports", "has_late_rows", "the same"),
    ("ModuleExports", "home", "the same"),
    ("ModuleExports", "kept_at", "the same, kept"),
    ("Table", "a_shelf_is_damaged", "a yes gives the check up"),
    ("Table", "at", "where rows lie, and nothing of any row"),
    ("Table", "by_need_if_any", "as `by_need`"),
    ("Table", "came_whole", "a no gives the check up"),
    ("Table", "get", "the watch notes what it hands out"),
    ("Table", "has_listed_all_since", "it answers nothing"),
    ("Table", "is_anothers", "as `whose`"),
    ("Table", "printing_a_goal", "it hands out nothing"),
    ("Table", "refused_bodies_mut", "as `refused_bodies`"),
    ("Table", "the_build_has", "it answers nothing"),
    ("Table", "the_group_binds", "as bound_in_the_group"),
    ("Table", "this_load_is_whole", "it counts a load"),
    (declared.strip_prefix("struct "))
    (lists.lines())
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    );
    );
    .collect();
    .map(|e| e.expect("an entry").path())
    /// `impl Trait for Ty {`
    /// `impl Ty {`
    /// `struct Ty {`
    [functions, fields]
    assert!(
    assert!(
    assert!(
    entries.sort();
    for (i, c) in rest.char_indices() {
    for (i, c) in text[open..].char_indices() {
    for (ty, path, folders, at_least) in TYPES {
    for at in entries {
    for file in files {
    for folder in folders {
    if let Some(rest) = line.strip_prefix("impl") {
    if under.is_file() {
    Inherent,
    let (mut functions, mut fields) = (BTreeSet::new(), BTreeSet::new());
    let (mut unlisted, mut gone, mut twice) = (Vec::new(), Vec::new(), Vec::new());
    let before = format!("\"{path}::");
    let crates = Path::new(env!("CARGO_MANIFEST_DIR"))
    let declared = visible(&format!("    {line}")).map_or(line.to_string(), str::to_string);
    let is_ty = |r: &str| {
    let lists = std::fs::read_to_string(crates.join("antt-elab/clippy.toml")).expect("clippy.toml");
    let mut depth = 0usize;
    let mut depth = 0usize;
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(under)
    let mut files = Vec::new();
    let rest = line.strip_prefix("    pub")?;
    match rest.strip_prefix('(') {
    of.chars()
    OfATrait,
    TheType,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy, PartialEq)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `clippy.toml`'s list. Put it in [`HARMLESS`] only if you can say why nothing that is saved can go by it.
//! A NEW READER fails this test. If what it hands out can reach a verdict, an elaborated term or the bytes of a saved file, put it on
//! A READER is: a function of the type that takes `&self` and is marked `pub` in some form, or stands in a trait's `impl` for the type; a field
//! and functions are open to the files under `elab/`); a function that takes `&mut self` or `self`; an `impl` outside the folders named
//! below, or one that writes the type by a path or behind a `&`.
//! for five types: each reader of theirs is on a list, or here with the reason why it need not be.
//! that is marked `pub` in some form. Of a type of another crate, plain `pub` alone counts. NOT SEEN: what is private (`Table`'s private fields
//! that look and record nothing, so that each use has to say why it may. This test holds the lists complete
//! The cache is right only if every look at another declaration is recorded. `crates/antt-elab/clippy.toml` lists the functions and fields
/// `rest` without the `<…>` that it begins with, if it begins with one.
/// moved.
/// of crates, in which the type's declaration and its `impl` blocks stand, and a number of functions that read below which the type must have
/// one there would end the block early or late. Then readers are missed, and the test says that listed ones are gone.)
/// The names that the list `list` of `clippy.toml` (`disallowed-methods`, say) has under `path`. A line that is commented out does not count.
/// The readers of `ty` (this file's head says what counts as one): the functions, and the fields. `ours`: the type is this crate's.
/// The readers that are on no list: the type, the function or field, and why nothing that is saved can go by it.
/// The text between the brace that `text[open..]` begins with and its partner. (It counts braces, those in strings and comments too: a lone
/// The types whose readers are listed: the name, the path that `clippy.toml` writes before a reader's name, the folders or files, under the folder
/// What stands after a visibility at the start of `line`, if it has one: `pub`, `pub(crate)`, `pub(super)`, `pub(in …)`.
/// Which block of `ty`'s the line opens, if any.
];
];
const HARMLESS: &[(&str, &str, &str)] = &[
const TYPES: &[(&str, &str, &[&str], usize)] = &[
enum Opens {
fn block(text: &str, open: usize) -> &str {
fn every_reader_is_on_a_list_or_has_its_reason() {
fn listed(lists: &str, list: &str, path: &str) -> BTreeSet<String> {
fn name_at_the_start(of: &str) -> String {
fn opens(line: &str, ty: &str) -> Option<Opens> {
fn past_parameters(rest: &str) -> &str {
fn readers(ty: &str, folders: &[PathBuf], ours: bool) -> [BTreeSet<String>; 2] {
fn sources(under: &Path, into: &mut Vec<PathBuf>) {
fn visible(line: &str) -> Option<&str> {
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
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
