// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's CHECKED ARTIFACT: its admitted kernel items in their binary form plus the
//! elaborator's interface for its names, written after the module is elaborated and read by an
//! importer INSTEAD of elaborating the module's source again (docs/packaging.md §4 "first form";
//! the binary body since format 10). The importer skips parsing, scope checking and
//! elaboration of the module and the kernel's check of its items too: a valid
//! artifact is believed (TRUST, below).
//!
//! This is the artifact docs/packaging.md §3's per-file Bazel action will produce and consume;
//! the cache directory under which `antt check` looks it up (`session/options.rs`, `Cache`) is the interim
//! driver until the `antt_library` rule exists, removable without touching the format.
//!
//! FORMAT (one file per module, `<library>.<module>.oantt` — NAMES,
//! below; a header of text lines, then a binary body; `antt print X.oantt` lists one for a reader):
//!
//! ```text
//! --@ antt-checked <FORMAT>
//! --@ seal <hex>                        the SHA-256 of all that the file says (format 98; `seal_of`)
//! --@ kernel <build id>
//! --@ module <library>.<module>        e.g. std.Path (NAMES, below;
//!                                       the bare module name in a session with no library)
//! --@ library <name>                    the module's library (empty for a session with none)
//! --@ source sha256:<hex>               the module's source bytes
//! --@ part <n>                          only in a PART of a module, which a step of a build carries for the
//!                                       steps above it (`crate::carried`); the number's
//!                                       bits are the `mod` lines above the module that are not `pub`,
//!                                       from the library's root down. The file then holds some of the module's
//!                                       items and rows, with a list of clusters in place of the items; its
//!                                       source line, its table's hashes and its interface line say nothing
//! --@ content sha256:<hex>              the module's CONTENT hash (format 23; `content_hash`): of all
//!                                       that a reader can see of it, and of nothing else
//! --@ exports sha256:<hex> sha256:<hex> the hashes of the module's own TABLE (format 26;
//!                                       `shallow_exports_hash`): of its `pub` rows, of all its rows
//! --@ shows <bytes>                     how many bytes of the body region, between the items and the
//!                                       reads, list what the module SHOWS its readers of its rows and
//!                                       items (format 26; `shows`): entries shaped like reads. The
//!                                       content hash is made of that list and the whole table's hash
//! --@ import <module> <sha256:<hex> | -> <sha256:<hex> | ->
//!                                       one per direct import, by its name: the hash of its table in
//!                                       each view that this module's scope check WENT THROUGH, or handed
//!                                       to a plug-in (format 26: the `pub` rows, all rows; `-` for any
//!                                       other view. Since format 32 what was asked of a view by name is
//!                                       among the reads: `ReadKind::Named`). Until format
//!                                       35 the line also stated that module's content hash (BYTES, below)
//! --@ saw <module> <sha256:<hex> | -> <sha256:<hex> | ->
//!                                       one per other module that this module's elaboration looked
//!                                       at (format 23): the owner of something that its reads name
//!                                       (an item, or since format 32 a spelling asked of its table),
//!                                       or a module whose table an import's leads into; with the
//!                                       table's hashes as on an import line
//! --@ stands <n …>                      any number of these (format 27; `Header::order_holds`): modules
//!                                       whose numbers one group's elaboration went by, least first,
//!                                       each by the place of its line among the import and saw lines
//! --@ written <name> <= | - | text>     any number of these (format 40; `Header::written_as_before`): an item of
//!                                       another module of which the display asked, while the module was checked, how
//!                                       it is written where its whole name would stand, or a path down from a
//!                                       qualifier above its module, with the answer: `=` so,
//!                                       `-` out of reach, or the text through a module that passes it on.
//!                                       Behind `-` (format 87), for each path to the item that gives arguments: the module, the names behind it,
//!                                       and what it gives (`antt_text::show::Applying`). What was printed need not be among what the file keeps.
//!                                       A dot or two behind the name say where an item of a block ends (`Around::as_asked`)
//! --@ passes <pub | own> <item | module> <spelling> <name>
//!                                       any number of these (format 40): the rows of the module's table under each
//!                                       spelling by which it passes on an item of another module, each with the item's
//!                                       whole name, and (format 41) its rows that denote modules, each with that
//!                                       module's whole name (`crate::elab::around::Node`): a run that leaves the module
//!                                       unopened answers the question of the `written` lines from them. `pub`: the row
//!                                       is marked so; `own`: only the module and those below it see it, and it is
//!                                       kept only if the module's text has a `mod` line, or a row of its spelling
//!                                       is `pub`. A part has them for the rows that it shows
//! --@ applies <pub | own> <item | module> <spelling> <name> <gives>
//!                                       likewise (format 87), the rows whose lines give arguments, each with what it gives
//!                                       (`antt_text::show::Gives`). One that gives just the module's own levels has a `passes` line too
//! --@ covers <pub | own> <text>         likewise, each text `Q.x` that a member covers (`crate::elab::around::Covered`)
//! --@ reaches <name …>                  what the display took for a module's name while the module
//!                                       was checked (format 23): the first segments of the names
//!                                       of what it reaches, sorted
//! --@ unowned                           only if some read of it was found to be nobody's, or its reads
//!                                       were not all recorded (format 23): the file is then
//!                                       never judged apart from the session (VALIDITY, below)
//! --@ over-parts                        only if the module reached, where the file was written, a module that
//!                                       came as a part (`crate::carried`)
//! --@ imports-written <name …>          its imports as written, in source order, the built-ins
//!                                       `Prim`/`Prim.Axiom` left out (the import graph is built
//!                                       from these without re-parsing the source; format 11).
//!                                       A path that goes through rows has two dots and the
//!                                       module's own name behind it
//! --@ not-had <name …>                  only if there is one: the modules to which a path of the text led and
//!                                       that could not be had, written as on the line above
//! --@ asked <kind> <word …>             any number of these: what the check asked of the project or of its host,
//!                                       with the answer (`AskedOutside`)
//! --@ declarations <n>                  how many surface declarations it admitted (for a summary)
//! --@ limits steps <n> bytes <m> [alone] nodes <k>
//!                                       the step limit, the byte budget and the room of the term
//!                                       arena of a run that elaborated the module; one line or
//!                                       several (format 15; the arena since format 31; VALIDITY, below).
//!                                       `alone`: this budget and no larger one
//! --@ natives <name …>                  the native extensions whose module its source names
//!                                       (format 16; VALIDITY, below); nothing after the key
//!                                       when there is none
//! --@ walked <name start end how …>     the modules that the reading of the text's names led to (format 34;
//!                                       `crate::scope::Walked`), sorted: each by its own whole name, with
//!                                       the place of the first name that led to it, in bytes of the text
//!                                       that the name stands in, and `n` if a name led into the module or
//!                                       `i` if it only declares an item that was named
//!                                       (`crate::scope::Led`); nothing after the key when there is none
//! --@ paths <name start end how …>      the dotted names of the text that were read as paths (format 36;
//!                                       `crate::scope::PathRead`), each spelling once, in the order in
//!                                       which they were first read: the names as spelled (`M._` for `use M.{}`), the place in
//!                                       bytes of the text, and `p` if the name stands behind `package`
//!                                       or `w` if not; nothing after the key when there is none. Among
//!                                       them, with `p`, what a name stands for behind a row that denotes
//!                                       a module: spelled nowhere, at the place of that name. A later
//!                                       run asks the tree of `mod` lines where these lead, and need not
//!                                       scope-check the text to know
//! --@ unused <start end …>              the leaves of the header's `use` lines that nothing uses (format
//!                                       37), by their places in bytes of the text;
//!                                       nothing after the key when there is none. A later run warns of
//!                                       them again, and goes by them for the module's place in the
//!                                       unfolding order
//! --@ warnings <one line of JSON>        what the header is warned of beside the unused leaves (format 44),
//!                                       each entry a list that begins with its kind.
//!                                       `["CoveredName", [start, end], spelling, module, [name, …]]`: the
//!                                       header gives the spelling both to an item and to the module, and
//!                                       members of the item cover those names of the module. With two
//!                                       more entries, a module's name and `true` or `false` (format 47):
//!                                       it is that module's table which gives the
//!                                       name to both, the spelling is a path of the text that goes
//!                                       through it, on a `use` line or in a declaration, the place is
//!                                       the path's, and the path stands behind `package` or not. The offsets
//!                                       count bytes of the text; `[]` when there is none. A later run
//!                                       warns of them again
//! --@ tactics <one line of JSON>         only if the check was asked for it: the calls of tactics, each
//!                                       `[declaration, tactic, in an abstract body, start, end]`
//!                                       (`crate::session::TacticCall`). It is believed, and a host may go by it
//! --@ handles <n …>                     of a module that a host built: the host's own handle for each
//!                                       ticket that its table gave out, by the ticket's number (format
//!                                       39); nothing after the key when there is
//!                                       none. Stored and handed back with what is reported at a ticket.
//!                                       Never compared, ordered or hashed; only their NUMBER is gone by:
//!                                       a place in this file is a range of the source or one of these
//! --@ holes <one line of JSON>           the reports of its declarations that have HOLES and stand in
//!                                       by their signatures (`--allow-holes`; format 17;
//!                                       VALIDITY, below), encoded as a record's are, toil
//!                                       included since format 29
//!                                       (`crate::incr::reuse::encode_reports`), with goals, whole or counted, the
//!                                       offsets counting bytes of the module's source; `[]`
//!                                       when it has none
//! --@ axioms <one line of JSON>          the reports of its declarations that are AXIOMS (format 41;
//!                                       AXIOMS, below), encoded as those of the
//!                                       holes line are, each with the axioms that it rests on
//!                                       (`rests_on`, format 52); `[]` when it has none
//! --@ rests-on <one line of JSON>        the axioms that the module's kernel items rest on (format
//!                                       52; AXIOMS, below): a sorted list of
//!                                       `[module, name]`; `[]` when there is none
//! --@ skipped <one line of JSON>         only in the file of a module that was NOT ADMITTED WHOLE (format 53;
//!                                       IN PART, below): the reports of its
//!                                       declarations that were plainly skipped, encoded as those of the
//!                                       holes line are, each with how far its signature got and the
//!                                       mentions that it was skipped for
//!                                       (`crate::incr::reuse::encode_skipped`)
//! --@ refused <one line of JSON>         only in such a file (format 53): the declared names of its other
//!                                       declarations that were not admitted
//! --@ notes <one line of JSON>           the module's NOTES (remarks that are not errors), so that
//!                                       a run that loads the module can still show them (format
//!                                       14): a list with one entry per declaration that has a
//!                                       note, `[name, kind, [start, end], [[[start, end],
//!                                       kind of note, message], …]]` (the note's kind since
//!                                       format 43: `crate::report::NoteKind::key`), the offsets
//!                                       counting bytes of the module's source;
//!                                       `[]` when none has one; the messages as the session that
//!                                       elaborated the module printed them ([`NotedDecl`])
//! --@ reads complete <n> <bytes> | incomplete
//!                                       whether the file carries EVERY read this module's groups
//!                                       made of other modules' items (format 12): n of them,
//!                                       in the last <bytes> bytes of the body region (`ARD2`,
//!                                       a name table, then per read its kind —
//!                                       scope / interface / body / con-shared / name-taken /
//!                                       module-named,
//!                                       `crate::records::ReadKind` — name, hash and, since format 26,
//!                                       the module that owns what it names; `encode_reads`);
//!                                       `antt print` lists them in words
//! --@ items <n>                         how many kernel items the body holds (format 24): what a run
//!                                       says of a module that it leaves unopened
//! --@ directory <bytes>                 how long the file's DIRECTORY is, which stands in the body behind the
//!                                       items (format 45; `crate::by_need`): of each
//!                                       item where its bytes begin, the kernel's name for it, a
//!                                       definition's place, and which other items must be in a
//!                                       session with it. A part has its index there
//! --@ head xxh64:<hex>                  a checksum of the lines above, the file's HEAD (format 25; XXH64
//!                                       since format 30). A module that a run leaves unopened is
//!                                       judged and reported by them
//! --@ interface <one line of JSON>       the elaborator's tables for the module's names (below; since
//!                                       format 18 each row has a "set": a `ruleset`'s members, each as
//!                                       `[stable name, marked ←]`, and `[]` in every other row);
//!                                       by far the longest line, parsed when first asked for
//! --@ digest xxh64:<hex>                a checksum (XXH64 since format 30) of every other byte of the
//!                                       file (header lines and body) but the list of what the module
//!                                       shows, which the content hash covers
//! --@ body <n>                          the header's last line: n bytes of body follow (the
//!                                       items, then what the module shows, then the reads blob if any)
//! <the admitted kernel items — definitions, data declarations (as the signatures the kernel
//!  derived them from), records; private ones included (bodies name them) —, each after what it
//!  mentions, in the binary form of antt-text's `binary` module: per-file tables of names, levels
//!  and references-by-stable-name, then per item its reachable term nodes>
//! ```
//!
//! The interface line is a JSON object: `globals` — per global the module entered in the
//! elaborator's table, in order: name, scope kind (with the LOCAL index of the sort or record a
//! constructor or field belongs to, and for a field the fixity its record's body declared),
//! declaration span, kernel reference BY NAME, level-parameter
//! names, implicit skeleton (since format 85 `{"instance": "x"}` for `⦃x⦄`), §4.11's verdict per telescope position (with the later positions that determine
//! an implicit one exactly, a bit for each from the next position on, `"args:6"`; a constructor's row goes on with its type's parameters), its `module _` prefix
//! (block number, level count, parameter count per block), since format 22 whether it is marked `unfoldable`, and since format 33
//! whether it is private; `exports` — the rows of the module's table that
//! denote what it declares itself (spelling, local global index, fixity, and since format 22 whether the row
//! is marked `pub` and whether `unfoldable`); `uses` — the rows that its `use` lines made (format 22: spelling, the
//! STABLE NAME of what the row denotes, another module's, fixity, whether the line is marked `pub` and whether
//! `unfoldable`); `modules` — the rows that denote modules (format 22: spelling, the module's name, whether the line
//! is marked `pub`); `derived` — §6.7's derived definitions per data declaration, by
//! kernel names; `beside-a-child`, only where there are any — the spellings of the rows that are spelled like a child which a `mod` line declares;
//! and only where a module has them, `takes` (the number of level parameters of its `module` line, or of `M`'s, under `use (M ..)`), `taken-at` (the levels at which a row of
//! `modules` takes its module) and the levels that a name passes, under `at` in a row of `uses` and, for a set's members, under `set-at` in its row (`antt_text::show::Passes::text`; `..` for a line `use (a.b ..)`); in a row of `globals`, `at-least` (the bounds of its level parameters); `blocks` (format 95: the named blocks, whose rows lie in the same lists, spelled `X.Y f`: `antt_formats::rows::Block`); in a row of `exports`, `shut` (passed on without `unfoldable`). Everything session-allocated (ids, file numbers) is written as a name or a
//! module-local index and re-allocated by the reader.
//!
//! NAMES (format 19): a module has ONE name, its library's and then its own
//! (`std.Path`; docs/packaging.md §2.2), in its own library's sessions and in a
//! dependent's alike, and its kernel names follow it (`std.Path.refl`; the built-in
//! `Prim…` names as they are). The file carries those names as the session has them: nothing is
//! translated on the way in or out. So the content hashes of a module's items, which go by name,
//! are the same in every session that holds them; a file's reads are compared in whichever session
//! meets it; and a module has one file and one RECORD PACK (`crate::records`), which a dependent's
//! session and the library's own write and use in turn.
//! A source-only marker (COVERAGE) is one per module like the artifact: a module whose
//! written body some session could not read back or re-admit is elaborated from source in every
//! session until its source or the build changes.
//!
//! VALIDITY (`Header::valid_for`): the kernel build id is this binary's, the source hash is the
//! current source's, each module on its `import` and `saw` lines has a file that this run wrote or took (and, of a file in the cache's own directory, the session asks that the module still reaches each module of its own library on its `saw` lines), and two tests hold — so a change in
//! anything that the module's elaboration is RECORDED as having looked at is seen, with no timestamps, and a change in
//! anything else is not asked about. The tests: every table that the module's scope check went through, or handed to a
//! plug-in, hashes as recorded, and what it asked of a table by name reads as recorded (format 32:
//! `ReadKind::Named`; so the module's import lines and unqualified names resolve as
//! they did; names reached THROUGH an import's table rows — an opened record's fields and their
//! fixities, dotted paths `R.f`, derived members `C.encode` — are held by the scope reads'
//! interface-record hashes instead), the reads section is complete, and every recorded read
//! still reads the same in this session (`crate::incr::first_stale_read` — exactly the per-group reuse rule's validity
//! half, over the whole module) — then what re-elaborating the module would produce is what the
//! artifact holds, and it is loaded. A run that may leave modules unopened first tries to judge the file APART from the
//! session (`Header::asks_more` says when it can): every table as recorded, and each read that has an
//! owner held to what that owner's file shows. If that holds, the module is left unopened; if not, it is
//! elaborated. Two things beside the reads are held in either case, since no read sees them: the order of the modules whose numbers the
//! elaboration went by (`Header::order_holds`), and how the items are written that a note shows and the header does not bring
//! (`Header::written_as_before`). BYTES (format 35): a file states nothing of a lower module but what its check read of
//! it. So its bytes follow from the module's text, what its check read, the names and import lines of the modules below,
//! the run's limits and the build; and, since format 40, where a `written` line has an answer, from the `deps` of the module's library
//! and the `mod` lines above the modules that it reaches, and from what other libraries pass on (`crate::passes`). PLUG-INS: a module that its plug-in fills is held as a text is. What the plug-in
//! asked of an import's table by name (`Filling::named`), and what antt asked while it read a term for it, is among the reads. A table
//! counts whole where the plug-in was handed it (`Filling::import`, `Scope::exports`), where the module uses its own syntax (all its
//! stated imports), and where the module cites an item for the sake of what the table reaches (`session::entry::MayCite`). Where it cites one
//! for the sake of a row that passes a name on, and no such row was asked for, the first one's spelling counts as asked for. A table that has
//! SYNTAX counts whole for whoever asks it anything. One that has an identity or a reach and no syntax is asked like any other
//! (`scope::Asked::of` says why). INTEGRITY (`Header::intact`): the digest line is a
//! checksum (`crate::checksum`) of the rest of the file as written — header, interface and body, but for the list of what the
//! module shows, which is held to the content hash when it is read; a file that no longer
//! matches it was damaged after it was written (truncated, edited) and is treated as absent: the
//! module is elaborated and a fresh artifact written. A damaged file is not evidence that this
//! build cannot read its own output; that case — an undamaged file this build wrote and its loader
//! refuses — is what the source-only marker below records. A run that may leave modules unopened reads and holds the
//! file's HEAD alone when it builds the graph ([`read_head`], `Header::head_intact`; format 25), and reads
//! and holds the whole file before it goes by more of it. The one file `antt check FILE` is
//! asked about is always elaborated from source (its imports come from artifacts); `antt check
//! DIR` loads every module of the project and its dependencies whose artifact is valid and
//! elaborates the rest. THE LIMITS (format 15): the file states the step limit
//! and the byte budget of the run that elaborated the module, and a run uses it when it has that step limit and
//! at least that budget, or that very budget if the line says `alone` ([`Header::not_for`]). Where no task goes over the budget, the same elaboration
//! runs to the same end under a higher one (in one admission order: docs/tooling.md). With more steps it need not: tactics and the search for a blank size their work
//! by the steps that are left. A run under other limits elaborates the module itself and adds its own line to those of the file
//! it passed over, if that file held in every other way and is the very file that the run made, but for those lines
//! ([`MadeUnder::beside`]): every line states limits under which some run made this file, and a run
//! uses the file when it fits any one of them. THE ARENA (format 31) stands
//! beside the two: how many term nodes the session's arena had room for. It is a session's limit and not a
//! task's, so it promises less: a run with as much room need not be able to check from nothing all that many
//! runs, each of which held little, put in the cache. What the line does is keep a run with LESS room than a file's maker from taking
//! a yes that it could perhaps not have reached itself. Whatever depends on
//! a limit's value and can leave a declaration admitted says so when it does
//! (`crate::incr::Recorder::limit_felt`), and such a module gets no artifact ([`NotWritten::FeltTheLimit`]), unless the limit is one that a file states:
//! steps or bytes. If bytes were met, its line says `alone`: it serves no larger budget. A check that carries says so of all that imports the module too. NATIVE EXTENSIONS (format 16): the file names
//! the extensions whose built-in module the module's own source names, and a run uses it when it
//! has enabled them all ([`Header::not_without`]). What it needs through its imports is not in the
//! line and need not be: a module's file is taken only if each module that it looked at has a file that the same run wrote or took.
//! A module that imports none, itself or through its imports, elaborates to the same items in the
//! same steps whatever is enabled, so one file serves runs with the flag and without. HOLES (format
//! 17): under `--allow-holes` a module every declaration of which is admitted or
//! stands in by its signature gets an artifact too. Its body holds each such declaration as a
//! definition with NO body, its holes line their reports, and only a run under the flag uses it
//! ([`Header::not_without_holes`]; the reader of the body refuses such an item to any other run,
//! `antt_text::binary::Bodyless`, whatever the header says), and loads it whole: it is never left unopened. A run without the flag does not take that file.
//! While the module's text keeps its holes, such a run writes no file for it, so it takes no file of a module that looked at the holed
//! one, by a `use` line or by a path alone. The run puts no marker over that file, which serves runs under the flag (tested in
//! `tests/plugin_uses.rs`, `no_file_that_rests_on_a_hole_is_taken_where_a_path_alone_leads_to_it`).
//! A file above does not state the hole beneath it. So once the
//! module has a file without holes, whether the run found one or wrote one over the holed file, the files above are
//! judged like any others, by VALIDITY (tested in `crates/antt/tests/cli_holes_filled.rs`). AXIOMS (format 41):
//! a module with an axiom gets an artifact like any other, which serves every run. Its body holds each axiom as a
//! definition with NO body, and its axioms line holds their reports. The line stands in the HEAD, so a run that takes the file, loaded or
//! left unopened, reports those rows, and its verdict and its list of axioms (`crate::session::axioms_of`) are those of the run that elaborated the
//! module. An axiom that came in unreported would be the one fault that such a list may not have, so the line is held to the body on both
//! sides. [`write`] returns no bytes unless the items that the kernel holds with no body are exactly the declarations of the two lines,
//! and every reader of the whole body is handed those names (`antt_text::binary::Bodyless::Exactly`) and refuses the whole body on any difference. A reader
//! of single items (`crate::by_need`) is handed them too, and refuses an item with no body that they lack; whether each name has its item it does not see, and there the
//! writer's word stands, as it does for a file that is left unopened. The list of the axioms that a run reaches is made of each module's
//! own axioms line. What a module RESTS ON (format 52) stands on its rests-on line: the axioms that its kernel items
//! mention, at any remove, through the bodies of abstract definitions too. A body below can take up an axiom and move nothing else that this
//! module read. So the file has a read (`ReadKind::RestsOn`) for each item of another module that one of its items mentions, taken from the
//! kernel's lists of mentions, with a hash of the axioms that the item is or rests on. While those reads hold, the line is what a check from
//! nothing would write.
//!
//! IN PART (format 53): a module that was not admitted whole gets an artifact all the same. It holds what was admitted. For a declaration that was
//! not, its interface has a row that stands for nothing in the kernel, as the session's table has, and one of two lines of the head names it. The file is for the module's
//! READERS first: they find a content hash, tables and a list of what the module shows, so they get artifacts of their own and are judged by VALIDITY like any others. A mention of a name
//! is a read whose hash says whether the name was admitted, so a reader goes stale when that turns. THE MODULE ITSELF is taken from such a file if the `refused` line is absent:
//! then all that was not admitted in it was PLAINLY SKIPPED, for resting on what was not admitted, and a run that takes the file, loaded or left unopened, reports those rows from the
//! `skipped` line, with the errors that the first run gave. While the file states a refusal, a run makes the module from source, words the refusal anew and takes nothing of the text
//! from the file, unless the record of what was judged keeps the refusals. NO SUCH FILE is written where something was not admitted for a reason that says nothing lasting of the text (a limit of the run, a caught panic,
//! a fault of antt's own). A run under `--allow-holes` writes and takes one like any other run: its file may state holes too, and is then for such
//! runs alone. It writes none where a declaration stands in and keeps more than goals, as with a probe. One that lies in a directory below the cache's own is not taken. No part is made of one (`crate::carried`).
//!
//! COVERAGE: a module that can have no artifact, not even in part (the cases just named), or whose written body a later load
//! refused before admitting anything (its digest intact: bytes this build wrote and cannot read),
//! is recorded "source-only" (`SOURCE_ONLY_MARK`, with the
//! reason) for its current source and this build: it is elaborated from source in every run. A marker that says that a load refused the written body is
//! left as it is until the source or the build changes; any other is written anew by each run; `antt check` counts such modules. (No
//! marker is put over an artifact of this build and source that the run left unused only for its
//! own options' sake, or for the sake of what else its session holds: the file serves other runs.
//! session/checking.rs, `for_other_limits`. None is written for a module that has no file only because it names such a module, or one that
//! the run printed and has no file of. And none goes over a whole file of this build and source that another process has written
//! since the run read the place: session/files.rs, `record_source_only`.)
//!
//! TRUST: a check either uses the cache or does not (forged or corrupted `oantt` files are no
//! worry). One that does believes a valid artifact whole. The
//! INTERFACE line decides the implicit skeletons and fixities a dependent's
//! elaboration sees, and which names are exported (bounds-checked; WHICH kernel item a name
//! stands for is held to the kernel: each row must name the item the kernel knows by the row's
//! own name, of its kind, `row_answers`; and every declaration site it
//! carries must be a position of the module's source, [`Header::sites_fit`]). (What signing the
//! files would and would not change: docs/parallelism.md, "Signed
//! object files" and the paragraph after it.) The NOTES line decides only
//! what antt prints and reports of a loaded module's notes: no item, no interface, no verdict
//! and no exit status reads it (its
//! offsets are checked against the source before they are used, [`Header::notes_fit`]). So are
//! the DECLARATIONS count, which a summary prints, and the LIMITS lines, which decide which runs
//! use the file: an edited one lets a run load what it could not have elaborated within its own.
//! The BODY's items are admitted on the verdicts recorded when it was written, with no kernel
//! check this run (`antt_terms::trust`; [`cache_grant`]). The validity and
//! integrity rules above establish that the file is undamaged and CLAIMS
//! to be this build's record of admitting these items for this source against these imports;
//! the digest is a checksum, so it detects damage, not authorship — whoever can write the
//! cache directory can write a valid-looking artifact. So the cache directory is in the trusted
//! base of every check that uses it (signing would move that trust, not end it: as above),
//! and so are antt-text's binary writer and reader (`antt_text::binary`):
//! the body is the ENCODED form of the checked items,
//! and what a load believes is what those bytes decode to,
//! installed after the kernel's scope pass alone (no typing), so a
//! body that is wrong can end a LATER check with an internal error rather than a
//! verdict (docs/soundness-ledger.md I13). [`write`] narrows the writer-and-reader part: it returns
//! no bytes that the reader does not give back as the checked items. Every such item
//! records that it was admitted on trust, and `antt check` / `antt report` say how many were
//! and which modules they belong to. `antt check --no-cache` reads no file of the cache and
//! checks everything.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: it writes and loads a module's saved file"
)]

use crate::ast::{GlobalId, ImplicitBinder};
use crate::checksum::Xxh64;
use crate::elab::around::Row;
use crate::elab::determined::{How, Told};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table};
use crate::hash::Set;
use crate::report::Note;
use crate::scope::{FileId, GlobalEntry, GlobalKind, GlobalTable, Import, ModuleExports, Site};
use crate::session::TacticCall;
use crate::span::Span;
pub(crate) use antt_bytes::reads::encode_reads;
pub use antt_bytes::reads::{OwnedRead, ReadRef, ReadsIn, named_read};
pub use antt_formats::envelope::{
    FORMAT, LINE_KEYS, SOURCE_ONLY_MARK, content_hash, digest_of, resealed, sha256, stated_format,
};
use antt_formats::envelope::{Lists, line_end};
pub(crate) use antt_formats::envelope::{
    as_the_file_states, has_its_sum, head_of, seal_of, sealed, written,
};
use antt_formats::head::OwnLines;
pub use antt_formats::head::{MadeUnder, ReadsSection, SeenLine, Stated};
pub(crate) use antt_formats::head::{rested_on, stands_for_nothing};
use antt_formats::rows::{self, AsJson as _, Object, StandsFor};
use antt_terms::Globals;
use antt_terms::globals::{DataName, ItemRef};
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef};
use antt_text::atoms::Unmarked;
use antt_text::digest::Installed;
use antt_text::show::Spelling;
use serde_json::{Value, json};

/// Why a run without `--allow-holes` has no artifact for a module whose cached file states holes
/// ([`Header::states_holes`]): the file is not parsed, digested or used for anything. It is left alone while it is of the module's text.
pub const HOLED_FILE: &str = "its artifact states declarations with holes, admitted by their signatures, which only a run that allows holes takes";

/// A hash of the sources this crate was compiled from. `build.rs` makes it, but a Bazel build runs no build
/// script: there a rule writes it into the crate `antt_source_stamp`.
#[cfg(not(bazel_build))]
const SOURCE_STAMP: &str = env!("ANTT_SOURCE_STAMP");
#[cfg(bazel_build)]
const SOURCE_STAMP: &str = antt_source_stamp::SOURCE_STAMP;

/// The crates whose sources [`SOURCE_STAMP`] covers.
#[cfg(all(test, not(bazel_build)))]
const SOURCE_STAMP_CRATES: &str = env!("ANTT_SOURCE_STAMP_CRATES");
#[cfg(all(test, bazel_build))]
const SOURCE_STAMP_CRATES: &str = antt_source_stamp::SOURCE_STAMP_CRATES;

/// Which build this process is, for the cache, and why it could not be told if it could not: a
/// hash of the sources this crate was compiled from (`build.rs`) joined with the LINKER'S BUILD ID
/// of the running executable ([`linker_build_id`]), so that no program linked
/// from other code shares it, and every copy of one executable does. When there is no build id
/// to read, a stamp of this one process. Computed once per process.
fn build_stamp() -> &'static (String, Option<String>) {
    static STAMP: std::sync::OnceLock<(String, Option<String>)> = std::sync::OnceLock::new();
    STAMP.get_or_init(|| {
        let sources = SOURCE_STAMP;
        match linker_build_id() {
            Ok(id) => (format!("src-{sources}.bid-{id}"), None),
            Err(why) => {
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos());
                let this = format!("unidentified-{}-{now}", std::process::id());
                (format!("src-{sources}.{this}"), Some(why))
            }
        }
    })
}

/// The running executable's build id, in hex: the linker's own hash of the file it wrote, kept in
/// a note inside the file ([`build_id_of`]). Read from the file the process was started from:
/// `/proc/self/exe` opens that file even after a rebuild has put another at its path. `Err`: why
/// there is none to read, and what to do about it.
fn linker_build_id() -> Result<String, String> {
    let mut exe = std::fs::File::open("/proc/self/exe").map_err(|e| {
        format!("it cannot open its own executable to read the build id (/proc/self/exe: {e}). antt finds its executable through /proc, as on Linux: on a system without it there is no cache")
    })?;
    build_id_of(&mut exe).ok_or_else(|| {
        "its executable has no build id that antt can read, which is the one a linker writes into a 64-bit little-endian ELF file. antt's cargo build asks for one on Linux (crates/antt/build.rs); under another build system, pass -Wl,--build-id to the compiler driver that links".to_string()
    })
}

/// The GNU build id of a 64-bit little-endian ELF file, in hex; `None` for any other file, for one
/// linked without a build id, and for one whose headers do not hold together. It is the note
/// named `GNU` of type 3 in a `PT_NOTE` segment. Three reads where the first such segment holds it:
/// the file header, the table of program headers, the segment.
fn build_id_of(file: &mut (impl std::io::Read + std::io::Seek)) -> Option<String> {
    use std::io::SeekFrom;
    let u16_at =
        |b: &[u8], at: usize| Some(u16::from_le_bytes(b.get(at..at + 2)?.try_into().ok()?));
    let u32_at =
        |b: &[u8], at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
    let u64_at =
        |b: &[u8], at: usize| Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?));
    let mut head = [0u8; 64];
    file.seek(SeekFrom::Start(0)).ok()?;
    file.read_exact(&mut head).ok()?;
    // the magic number, then the class (2: 64-bit) and the byte order (1: little-endian)
    if head[..6] != *b"\x7fELF\x02\x01" {
        return None;
    }
    let (table_at, entry, entries) = (
        u64_at(&head, 32)?,
        usize::from(u16_at(&head, 54)?),
        usize::from(u16_at(&head, 56)?),
    );
    // (an entry is 56 bytes; a table is a dozen or so)
    if !(56..=256).contains(&entry) {
        return None;
    }
    let mut table = vec![0u8; entry * entries];
    file.seek(SeekFrom::Start(table_at)).ok()?;
    file.read_exact(&mut table).ok()?;
    for ph in table.chunks_exact(entry) {
        const PT_NOTE: u32 = 4;
        let (segment, at, size, align) = (
            u32_at(ph, 0)?,
            u64_at(ph, 8)?,
            u64_at(ph, 32)?,
            u64_at(ph, 48)?,
        );
        // (a note segment is tens of bytes; one past this size is not read)
        if segment != PT_NOTE || size > 1 << 16 {
            continue;
        }
        let mut notes = vec![0u8; size as usize];
        file.seek(SeekFrom::Start(at)).ok()?;
        file.read_exact(&mut notes).ok()?;
        // Notes are padded to their segment's alignment. But the linker mold puts notes that are padded to 4 into a
        // segment that is aligned to 8, so such a segment is read both ways.
        let paddings: &[usize] = if align == 8 { &[8, 4] } else { &[4] };
        if let Some(id) = (paddings.iter()).find_map(|to| build_id_among(&notes, *to)) {
            return Some(id);
        }
    }
    None
}

/// The build id among `notes`. Each note has the lengths of its name and its contents and its type, four bytes each,
/// then the name and the contents, each followed by padding up to an offset that is a multiple of `to`.
fn build_id_among(notes: &[u8], to: usize) -> Option<String> {
    const NT_GNU_BUILD_ID: usize = 3;
    let u32_at =
        |at: usize| Some(u32::from_le_bytes(notes.get(at..at + 4)?.try_into().ok()?) as usize);
    let pad = |n: usize| n.checked_next_multiple_of(to);
    let mut p = 0;
    loop {
        let (name_len, len, kind) = (u32_at(p)?, u32_at(p + 4)?, u32_at(p + 8)?);
        let name = p + 12;
        let contents = pad(name.checked_add(name_len)?)?;
        let id = notes.get(contents..contents.checked_add(len)?)?;
        if kind == NT_GNU_BUILD_ID && notes[name..name + name_len] == *b"GNU\0" && !id.is_empty() {
            return Some(id.iter().map(|b| format!("{b:02x}")).collect());
        }
        p = pad(contents + len)?;
    }
}

/// Whether this process could tell which build it is ([`build_stamp`]). When it could not,
/// nothing in a cache matches it and nothing it writes there is ever used: a host should run
/// without a cache, and say so (`antt` does).
pub fn build_is_identified() -> bool {
    build_stamp().1.is_none()
}

/// Why this process could not tell which build it is, and what to do about it, after "antt cannot
/// tell which build it is:"; `None` when it could ([`build_is_identified`]).
pub fn build_unidentified_because() -> Option<&'static str> {
    build_stamp().1.as_deref()
}

/// The build's stamp alone, as `antt report` prints it (`antt.kernel_build`).
pub fn kernel_build() -> &'static str {
    &build_stamp().0
}

/// What an artifact records as the build that checked it, and what a reader requires to match:
/// the format version, this crate's version, and the build's stamp ([`build_stamp`]), so that
/// two builds never share artifacts: sharing would let one build's elaborator decide what
/// another build's dependents import.
pub fn kernel_id() -> String {
    format!(
        "antt-checked-{FORMAT}/{}/{}",
        env!("CARGO_PKG_VERSION"),
        kernel_build()
    )
}

/// [`kernel_id`] taken apart again, for whoever is shown a file's `--@ kernel` line and is not to cut it by hand ([`Header::json`]): the format's number, this
/// crate's version, the stamp of the sources (`src`) and the linker's build id of the executable (`bid`; `null` for a process that could not tell which
/// build it was). `None`: the line is not of that form.
fn kernel_parts(line: &str) -> Option<Value> {
    let mut parts = line.strip_prefix("antt-checked-")?.splitn(3, '/');
    let (format, version, stamp) = (parts.next()?, parts.next()?, parts.next()?);
    let (src, rest) = stamp.strip_prefix("src-")?.split_once('.')?;
    Some(json!({
        "format": format.parse::<u32>().ok()?,
        "version": version,
        "src": src,
        "bid": rest.strip_prefix("bid-"),
    }))
}

/// The tables of OTHER modules that a view of a module's table leads into, each with whether it is that module's
/// whole table. A path may go on through a row that
/// denotes a module, into that module's table, and on: each such table once (it is that module's one view from
/// outside: [`crate::scope::ModuleRow::table`]). And `Plugin::build` resolves names, on the importer's behalf, against the export sets of the modules
/// that a plug-in's module's own text imports (`Reach::get`): those of `exports` itself, each in the view that the plug-in's module has
/// of it. From such a set a plug-in can go on through the rows that denote modules, so what those lead into is here too. (It cannot
/// go on to what such a set itself reaches.)
pub fn led_into(exports: &ModuleExports) -> Vec<(&ModuleExports, bool)> {
    let mut held: crate::hash::Set<&str> = Default::default();
    let mut met: Vec<(&ModuleExports, bool)> = Vec::new();
    let (mut t, mut at) = (exports, 0);
    let mut reach = exports.reach.sets();
    loop {
        for row in &t.modules {
            if held.insert(row.table.module.as_str()) {
                met.push((&row.table, false));
            }
        }
        // (when the rows have been followed to their end, the next of the sets that are reached, and then its rows)
        if at == met.len()
            && let Some(set) = reach.next()
        {
            let whole = ModuleExports::seen_whole_from(&set.module, &exports.module);
            met.push((&**set, whole));
        }
        let Some((next, _)) = met.get(at) else { break };
        (t, at) = (next, at + 1);
    }
    met
}

/// The hash of one view of a module's TABLE ([`ModuleExports`]: every row, or the `pub` rows) as a scope check
/// consumes it: every spelling in order with its fixity, the stable (kernel) name of the global it denotes, what kind of thing
/// that is, whether it owns a namespace, and its marks; then the rows that denote modules; then what only a plug-in says.
/// Another module's table stands in it by that module's name alone. So it is a function of what the module itself
/// says, and it is under the module's content hash ([`content_hash`]).
///
/// An importer's file records it for each view that its scope check went through or handed to a plug-in, and, if it may have gone on, for each table
/// that those views lead into ([`led_into`]; the `import` and `saw` lines). While all of them are as recorded, the same tables
/// are led into (which those are is under the hashes), so whatever was learned by going through them stands. What was asked of a
/// view by name is among the importer's reads ([`spelled`]; until format 32 every view that an importer had was recorded
/// here). What an importer then reads OF each global is the other recorded reads' business.
///
/// The table is taken apart with every field named and no `..`: whoever adds a field must say here whether the hash holds it, or why not.
pub fn shallow_exports_hash(table: &Table, g: &Globals, t: &ModuleExports) -> String {
    let ModuleExports {
        // a hash is always stored beside the module's name
        module: _,
        // each view's hash is kept in a place of its own (`Header::tables`, `SeenLine::tables`); two views can hash alike
        whole: _,
        // a number of this run, only compared with others of the same run
        file: _,
        names,
        modules,
        // no reader can go through it, and a scope check that asks of one spelling gets a read of that spelling ([`crate::scope::LeftOut`])
        hidden: _,
        // (these three are held row by row: [`NameRow::of`])
        sealed: _,
        namespaces: _,
        beside_a_child: _,
        // (these two: [`hash_supplied`])
        syntax: _,
        identity: _,
        reach,
        takes,
        // (hashed with the row that denotes the module)
        taken_at: _,
        // (it follows from the name)
        block_in: _,
    } = t;
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt-exports-shallow-4");
    h.u64(names.len() as u64);
    hash_exported_names(&mut h, table, g, t);
    h.u64(modules.len() as u64);
    for crate::scope::ModuleRow {
        spelling,
        table: denoted,
        public,
    } in modules
    {
        h.bytes(spelling.characters().as_bytes());
        h.bytes(stated_name(denoted).as_bytes());
        h.bytes(&[u8::from(*public)]);
        h.bytes(passes_held(table, g, &denoted.taken_at).as_bytes());
    }
    h.u64(u64::from(*takes));
    hash_supplied(&mut h, t);
    // (as a set: a step that has a library only as parts lists the same imports in another order, and `Reach::get` goes by name)
    let reach: std::collections::BTreeSet<_> = (reach.names())
        .map(|(written, module, _)| (written, module))
        .collect();
    h.u64(reach.len() as u64);
    for (written, module) in reach {
        h.bytes(written.as_bytes());
        h.bytes(module.as_bytes());
    }
    format!("sha256:{}", h.finish().to_hex())
}

/// The fields of a [`ModuleSlice`] of which the content hash is made.
pub(crate) struct Showing<'a> {
    pub rows: &'a [GlobalId],
    pub own: &'a Own,
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    pub exports: &'a ModuleExports,
}

/// What a file of the module would say: [`shows`], as a list and as bytes, the hash of the whole table, and the content hash.
pub(crate) fn content_of(
    g: &Globals,
    table: &Table,
    m: &Showing<'_>,
) -> (Vec<crate::records::Read>, Vec<u8>, [String; 2]) {
    let shows = shows(g, table, m);
    let bytes = encode_reads(
        &(shows.iter().cloned())
            .map(|read| OwnedRead { read, owner: None })
            .collect::<Vec<_>>(),
    );
    let whole_table = shallow_exports_hash(table, g, m.exports);
    let content = content_hash(&whole_table, &bytes);
    (shows, bytes, [whole_table, content])
}

/// What a module SHOWS its readers of its rows and items (format 26): one entry for each thing that a read of another
/// module's can name, keyed as reads are keyed and with the hash that such a read records now. A row's hash (a
/// scope read); a definition's interface and body hashes, and its place among the module's definitions (format 28);
/// a data declaration's hash under each of its sorts' names, a
/// record's (an interface read); for each constructor which other declarations share its name; and, for each view of its table,
/// what the view says of each spelling (format 32; [`Spelled`]). The file holds the
/// list ([`Stated::parsed_shows`]), so that a reader's file can be judged with the module unopened. In the order of
/// (name, kind), as the file has it: [`Shown::hash_of`] finds an entry.
pub(crate) fn shows(g: &Globals, table: &Table, m: &Showing<'_>) -> Vec<crate::records::Read> {
    use crate::records::{Read, ReadKind};
    let mut shown: std::collections::BTreeMap<(std::sync::Arc<str>, u8), Read> = Default::default();
    let mut show = |kind: ReadKind, name: std::sync::Arc<str>, hash| {
        let key = (std::sync::Arc::clone(&name), kind.tag());
        shown.insert(key, Read { kind, name, hash });
    };
    // (of two rows with one name a reader finds the one with the higher id, `crate::incr::NameIndex`: so that one is put
    // in last)
    let mut rows = m.rows.to_vec();
    rows.sort();
    for row in rows {
        show(
            ReadKind::Scope,
            table.stable_name(g, row),
            table.rhash(g, row),
        );
    }
    // (a place is counted over the definitions that are there: an id that was spent on something refused or withdrawn is
    // nothing that a reader can see)
    let defs = m.own.defs(g);
    let (hashes, held) = (
        table.hashes(g),
        "there is a hash of every item that the kernel holds",
    );
    for (place, (id, d)) in defs.enumerate() {
        let iface_hash = hashes.iface_hash(id).expect(held);
        let body_hash = hashes.body_hash(id).expect(held);
        show(ReadKind::Iface, std::sync::Arc::clone(&d.name), iface_hash);
        show(ReadKind::Body, std::sync::Arc::clone(&d.name), body_hash);
        // (only which of two places is the greater is ever asked: [`Shown::stand`])
        let place = antt_text::digest::rank_read(place as u64);
        show(ReadKind::Standing, std::sync::Arc::clone(&d.name), place);
    }
    for d in m.own.datas(g) {
        let hash = hashes.data_hash(d.id).expect(held);
        for s in &d.sorts {
            show(ReadKind::Iface, std::sync::Arc::clone(&s.name), hash);
        }
        for c in &d.cons {
            let name = format!("{} {}", d.sorts[0].name, c.name);
            let shared = crate::incr::con_shared_now(g, &d.sorts[0].name, &c.name);
            show(ReadKind::ConShared, name.into(), shared);
        }
    }
    for r in m.own.records(g) {
        let hash = hashes.record_hash(r.id).expect(held);
        show(ReadKind::Iface, std::sync::Arc::clone(&r.name), hash);
    }
    // (an item that is no axiom and rests on none has no entry)
    for (name, hash) in m.items_resting {
        show(ReadKind::RestsOn, std::sync::Arc::clone(name), *hash);
    }
    for view in [m.exports, &m.exports.outside()] {
        for t in std::iter::once(view).chain(view.blocks().map(|it| &**it.0)) {
            let whole = t.block_path().map(|_| ALL_OF_A_BLOCK);
            for spelling in spellings(t).into_iter().chain(whole) {
                let name = named_read(view.whole, &stated_spelling(t, spelling));
                let says = spelled(table, g, t, spelling).hash();
                show(ReadKind::Named, name.into(), says);
            }
        }
    }
    shown.into_values().collect()
}

/// The list of what a module shows its readers ([`shows`]), as a run keeps it to look entries up in. A run keeps such a list for every module that it
/// leaves unopened, and every read of every kept file is looked up in one. So the names stand end to end in one piece of memory, each once, and the
/// entries of one name stand together in another.
///
/// It is made of a list in the order of (name, kind), as [`shows`] gives one and a file holds it. Of a list in another order not every entry need be found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shown {
    /// the names, end to end
    text: Vec<u8>,
    /// the names, in the list's order
    names: Vec<ShownName>,
    /// the entries, in the list's order: each one's kind ([`crate::records::ReadKind::tag`]) and hash
    entries: Vec<(u8, antt_text::hash::Digest)>,
    /// A hash table of places in `names`, each plus one; 0 is free. A name lies in one of its [`Shown::slots_for`]. Empty: the names are few, or too many have one hash, and they are searched by halves.
    slots: Vec<u32>,
}

/// A name of a [`Shown`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ShownName {
    /// where it ends in `text`: it begins where the name before it ends
    text_end: usize,
    /// where its entries end in `entries`: they begin where those of the name before it end
    entries_end: usize,
}

impl Shown {
    /// Of the entries `list`, in their order.
    pub fn of<'n>(list: impl IntoIterator<Item = ReadRef<'n>>) -> Shown {
        let list = list.into_iter();
        let mut shown = Shown::default();
        shown.entries.reserve(list.size_hint().0);
        for entry in list {
            let last = shown.names.len().checked_sub(1);
            if last.is_none_or(|last| shown.name(last) != entry.name.as_bytes()) {
                shown.text.extend_from_slice(entry.name.as_bytes());
                shown.names.push(ShownName {
                    text_end: shown.text.len(),
                    entries_end: shown.entries.len(),
                });
            }
            shown.entries.push((entry.kind.tag(), entry.hash));
            (shown.names.last_mut().expect("just seen or pushed")).entries_end =
                shown.entries.len();
        }
        crate::hash::fit(&mut shown.text);
        crate::hash::fit(&mut shown.names);
        shown.slots = shown.by_hash().unwrap_or_default();
        shown
    }

    /// Which of so many `slots` may have the place of `name`, in the order in which they are tried. At most 64 are: a text can choose names with one hash.
    fn slots_for(name: &[u8], slots: usize) -> impl Iterator<Item = usize> {
        use std::hash::BuildHasher;
        let hash = antt_terms::store::FixedState::default().hash_one(name);
        let from = (((hash >> 32) * slots as u64) >> 32) as usize;
        (from..slots).chain(0..from).take(64)
    }

    fn by_hash(&self) -> Option<Vec<u32>> {
        let mut slots = vec![0; 2 * Some(self.names.len()).filter(|names| *names >= 16)?];
        for at in 0..self.names.len() {
            let free = Self::slots_for(self.name(at), slots.len()).find(|it| slots[*it] == 0)?;
            slots[free] = u32::try_from(at + 1).ok()?;
        }
        Some(slots)
    }

    /// How much memory it takes.
    pub(crate) fn bytes(&self) -> usize {
        let lists = size_of_val(&self.names[..]) + size_of_val(&self.entries[..]);
        self.text.len() + lists + size_of_val(&self.slots[..])
    }

    /// Whether this view of the module's table has a row that denotes a module ([`Spelled::passed_on`]).
    pub(crate) fn a_row_for_a_module(&self, seen: Seen) -> bool {
        let view = named_read(seen == Seen::Whole, "");
        (self.hash_of(crate::records::ReadKind::Named, &view)).is_some()
    }

    /// [`Shown::of`] the list as [`shows`] gives it.
    pub fn of_reads(list: &[crate::records::Read]) -> Shown {
        Shown::of(list.iter().map(|r| ReadRef {
            kind: r.kind,
            name: &r.name,
            hash: r.hash,
            owner: None,
        }))
    }

    /// The name at place `at` of `names`.
    fn name(&self, at: usize) -> &[u8] {
        let from = at
            .checked_sub(1)
            .map_or(0, |before| self.names[before].text_end);
        &self.text[from..self.names[at].text_end]
    }

    /// The place of `name` in `names`.
    fn place_of(&self, name: &[u8]) -> Option<usize> {
        use std::cmp::Ordering::{Equal, Greater, Less};
        if !self.slots.is_empty() {
            let slots = Self::slots_for(name, self.slots.len());
            let mut places = slots.map_while(|it| (self.slots[it] as usize).checked_sub(1));
            return places.find(|at| self.name(*at) == name);
        }
        // A search by halves. The names are long and begin alike, with their module's name. What `name` has in common with the nearest name found to stand
        // before it, and with the nearest found to stand after it, it has in common with every name between those two: that much is not compared again.
        let (mut from, mut to) = (0, self.names.len());
        let (mut with_lower, mut with_upper) = (0, 0);
        while from < to {
            let at = from + (to - from) / 2;
            let other = self.name(at);
            // (no longer than either: no list, in whatever order, makes this panic)
            let known = with_lower.min(with_upper).min(other.len());
            let same = known + alike(&other[known..], &name[known..]);
            // (bytes are in the order of the texts that they spell, and a text stands before what it begins)
            match other.get(same).cmp(&name.get(same)) {
                Less => (from, with_lower) = (at + 1, same),
                Greater => (to, with_upper) = (at, same),
                Equal => return Some(at),
            }
        }
        None
    }

    /// All that the module shows under `name`.
    pub(crate) fn under(&self, name: &str) -> ShownUnder<'_> {
        let Some(at) = self.place_of(name.as_bytes()) else {
            return ShownUnder(&[]);
        };
        let from = at
            .checked_sub(1)
            .map_or(0, |before| self.names[before].entries_end);
        ShownUnder(&self.entries[from..self.names[at].entries_end])
    }

    /// The hash that the module shows for a read of this kind and name. `None`: it shows none. (Of a spelling that means that the view says nothing of
    /// it: [`Shown::says`].)
    pub fn hash_of(
        &self,
        kind: crate::records::ReadKind,
        name: &str,
    ) -> Option<antt_text::hash::Digest> {
        self.under(name).hash(kind)
    }

    /// What the module's table says of a view and a spelling (`name`: [`named_read`]): what a [`crate::records::ReadKind::Named`] read of that table would
    /// record now.
    pub fn says(&self, name: &str) -> antt_text::hash::Digest {
        self.hash_of(crate::records::ReadKind::Named, name)
            .unwrap_or(crate::records::NAME_FREE)
    }

    /// Whether the definitions `names` (with a space between), all of the module, stand in that order in it: what a
    /// [`crate::records::ReadKind::Standing`] read of its definitions asks.
    pub fn stand(&self, names: &str) -> bool {
        let place =
            |d: &str| (self.hash_of(crate::records::ReadKind::Standing, d)).map(|place| place.0);
        crate::incr::out_of_order(names, place).is_none()
    }
}

/// The entries that a [`Shown`] has for one name.
#[derive(Clone, Copy)]
pub(crate) struct ShownUnder<'s>(&'s [(u8, antt_text::hash::Digest)]);

impl ShownUnder<'_> {
    pub(crate) fn hash(self, kind: crate::records::ReadKind) -> Option<antt_text::hash::Digest> {
        let entry = self.0.iter().find(|(tag, _)| *tag == kind.tag());
        entry.map(|(_, hash)| *hash)
    }
}

/// How many bytes `a` and `b` have in common from the start.
fn alike(a: &[u8], b: &[u8]) -> usize {
    let words = (a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0)).take_while(|(a, b)| a == b);
    let from = 8 * words.count();
    from + (a[from..].iter().zip(&b[from..]))
        .take_while(|(a, b)| a == b)
        .count()
}

/// What only a plug-in says of its module. What a use of its syntax builds is no recorded read of an
/// importer's, so the identity that stands for it is held by [`shallow_exports_hash`], with the syntax that
/// an import line resolves against. (Who is held to that hash: `crate::scope::Asked::of`.)
fn hash_supplied(h: &mut antt_text::hash::Sha256, exports: &ModuleExports) {
    h.u64(exports.syntax.len() as u64);
    for syntax in &exports.syntax {
        h.bytes(syntax.as_bytes());
    }
    h.bytes(exports.identity.as_bytes());
}

/// The rows of `exports` that denote globals, as [`shallow_exports_hash`] holds them: each row's spelling, then what a [`NameRow`] says of it.
fn hash_exported_names(
    h: &mut antt_text::hash::Sha256,
    table: &Table,
    g: &Globals,
    exports: &ModuleExports,
) {
    for imp in &exports.names {
        h.bytes(imp.spelling.as_bytes());
        NameRow::of(table, g, exports, imp).hash_into(h);
    }
}

/// What a row of a module's table that denotes a global says, its spelling apart: all by which a reader of the table can tell it from
/// another row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameRow {
    /// its fixity, as a cached file states one, or `-`
    pub fixity: String,
    /// the stable (kernel) name of the global that it denotes
    pub denotes: String,
    /// what kind of thing that global is, and where its module's name ends, which its stable name does not say; of a constructor, the constructor's own type too. (A
    /// constructor's stable name has the FIRST type of its declaration, so one that moves from one type of a `mutual` block to another
    /// keeps it. And `use` lines look at the constructor's own type: two of their items may share a spelling only if they are
    /// constructors of different types.)
    pub kind: String,
    /// whether that global has members written after a dot
    pub namespace: bool,
    pub public: bool,
    pub unfold: bool,
    /// of a row of the whole table: what [`ModuleExports::outside`] would make of its `unfold`. (A module below may pass the row on.)
    pub sealed: bool,
    /// [`ModuleExports::beside_a_child`] lists the row
    pub beside_a_child: bool,
    /// what the name passes and what the module takes, as text; empty if both are nothing
    pub passes: String,
}

impl NameRow {
    fn of(
        table: &Table,
        g: &Globals,
        exports: &ModuleExports,
        imp: &crate::scope::Import,
    ) -> NameRow {
        let home = module_of_row(table, imp.global, &table.stable_name(g, imp.global)).len();
        NameRow {
            fixity: (imp.fixity.as_ref()).map_or("-".to_string(), |f| fixity_json(f).to_string()),
            denotes: crate::incr::stable_name(table, g, imp.global).to_string(),
            kind: format!("{} {home}", NameRow::kind_of(table, g, imp.global)),
            namespace: exports.is_namespace(imp),
            public: imp.public,
            unfold: imp.unfold,
            sealed: exports.sealed.contains(&imp.global),
            beside_a_child: exports.beside_a_child.contains(&imp.spelling),
            passes: passes_said(exports, passes_held(table, g, &imp.passes)),
        }
    }

    /// [`NameRow::kind`] of a row that denotes `global`.
    fn kind_of(table: &Table, g: &Globals, global: GlobalId) -> String {
        let row = table.whether_it_waits_or_not(global);
        match row.kernel {
            // (by the name by which a file that passes the row on finds it again: it tells a constructor from a definition, and one module's row from another's)
            KernelRef::Unadmitted => {
                let (name, marks) = (table.stable_name(g, global), (row.pattern, row.instance));
                match marks {
                    (false, false) => format!("not admitted: {name}"),
                    _ => format!("not admitted: {name} {marks:?}"),
                }
            }
            _ if row.pattern && row.instance => "pattern and instance".into(),
            _ if row.pattern => "pattern".into(),
            KernelRef::Set if row.instance => "instances".into(),
            _ if row.instance => "instance".into(),
            _ if row.kind == GlobalKind::Bundle => "bundle".into(),
            // (no `use` line looks at whether the KERNEL has a definition sealed. Who may unfold it is [`NameRow::sealed`])
            KernelRef::Waiting(_) if row.kind == GlobalKind::Record => "record".into(),
            KernelRef::Waiting(_) if matches!(row.kind, GlobalKind::Field { .. }) => "field".into(),
            KernelRef::Def(_) | KernelRef::Sealed(_) | KernelRef::Waiting(_) => "definition".into(),
            KernelRef::Sort(_) => "type".into(),
            KernelRef::Con(c) => {
                let own = |d: &antt_terms::data::DataDecl| {
                    let own = d.cons[c.con as usize].sort;
                    d.sorts[own as usize].name.to_string()
                };
                let own = g.data(c.data).map(own).unwrap_or_default();
                format!("constructor of {own}")
            }
            KernelRef::Record(_) => "record".into(),
            KernelRef::Field(_) => "field".into(),
            KernelRef::Set => "ruleset".into(),
            KernelRef::Tactic(_) => "tactic".into(),
        }
    }

    fn hash_into(&self, h: &mut antt_text::hash::Sha256) {
        h.bytes(self.fixity.as_bytes());
        h.bytes(self.denotes.as_bytes());
        h.bytes(self.kind.as_bytes());
        let marks = [
            self.namespace,
            self.public,
            self.beside_a_child,
            self.unfold,
            self.sealed,
        ];
        h.bytes(&marks.map(u8::from));
        h.bytes(self.passes.as_bytes());
    }
}

/// `passes` as a reader is held to it: with a word for each line that was not admitted, so that its admission moves the hash.
fn passes_held(table: &Table, g: &Globals, passes: &crate::ast::Passes) -> String {
    let line = |row| table.whether_it_waits_or_not(GlobalId(row)).kernel;
    let refused = passes
        .rows()
        .filter(|it| line(*it) == KernelRef::Unadmitted);
    table.passes_said(g, passes) + &" not admitted".repeat(refused.count())
}

/// [`NameRow::passes`]
fn passes_said(of: &ModuleExports, text: String) -> String {
    match of.takes_in_all() {
        (0, 0) if text.is_empty() => text,
        (takes, 0) => format!("takes {takes} passes {text}"),
        (takes, _) => format!("takes {takes} and terms, passes {text}"),
    }
}

/// All that one view of a module's table says of one SPELLING ([`spelled`]): what a scope check can learn by asking for it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Spelled {
    /// the rows of that spelling that denote globals, in the table's order: several where constructors share it
    pub names: Vec<NameRow>,
    /// the row of that spelling that denotes a module: that module's name, and whether the row is `pub`
    pub module: Option<(String, bool)>,
    /// the view leaves out a row of that spelling. (Whoever asks is told that it is private; and a path by a module's whole
    /// name is taken only if the module has its next segment, "even one hidden from this file".)
    pub hidden: bool,
    /// Under the EMPTY spelling, which no text can write: all the rows of the view that denote modules, each with its spelling, that module's
    /// name, whether the row is `pub` (a whole view has the private ones too), and the stable name of the item with members that shares its spelling, in the table's order.
    /// It is what a printed text hangs on that may write an item behind such a row, `Q.AA.x`: a row that comes may give a way, or a shorter one, and a member
    /// of an item that comes may cover one.
    pub passed_on: Vec<(String, String, bool, Option<String>)>,
    /// the view is a part's that lacks rows ([`crate::scope::LeftOut`]): it counts only where nothing is found
    pub lacks_rows: bool,
    /// Of the row that denotes a module, [`NameRow::passes`]. Under the empty spelling: that of each such row. Under [`WHAT_IT_TAKES`]: what the module takes. Under
    /// [`ALL_OF_A_BLOCK`]: the hash of the block's table.
    pub takes: Vec<String>,
}

impl Spelled {
    /// What a [`crate::records::ReadKind::Named`] read records: [`crate::records::NAME_FREE`] where the view says nothing of the spelling, or [`crate::records::NAME_NOT_CARRIED`].
    pub fn hash(&self) -> antt_text::hash::Digest {
        let nothing = Spelled {
            lacks_rows: self.lacks_rows,
            ..Spelled::default()
        };
        if *self == nothing {
            return match self.lacks_rows {
                true => crate::records::NAME_NOT_CARRIED,
                false => crate::records::NAME_FREE,
            };
        }
        let mut h = antt_text::hash::Sha256::new();
        h.bytes(b"antt-spelled-1");
        h.u64(self.names.len() as u64);
        for row in &self.names {
            row.hash_into(&mut h);
        }
        match &self.module {
            Some((module, public)) => {
                h.bytes(module.as_bytes());
                h.bytes(&[1, u8::from(*public)]);
            }
            None => h.bytes(&[0]),
        }
        h.bytes(&[u8::from(self.hidden)]);
        h.u64(self.passed_on.len() as u64);
        for (spelling, module, public, beside) in &self.passed_on {
            h.bytes(spelling.as_bytes());
            h.bytes(module.as_bytes());
            h.bytes(&[u8::from(*public)]);
            h.str(beside.as_deref().unwrap_or_default());
        }
        self.takes.iter().for_each(|it| h.bytes(it.as_bytes()));
        h.finish()
    }
}

/// What the view `t` of a module's table says of `spelling`. What only a plug-in says of its module (its syntax, its identity, what
/// it reaches) is not in it: [`shallow_exports_hash`] holds that.
pub fn spelled(table: &Table, g: &Globals, t: &ModuleExports, spelling: &str) -> Spelled {
    let (block, spelling) = match rows::at_the_blank(spelling) {
        Some((path, spelling)) => (Some(t.block_or_its_lack(path, t.whole)), spelling),
        None => (None, spelling),
    };
    let t = block.as_deref().unwrap_or(t);
    if spelling == ALL_OF_A_BLOCK {
        let takes = vec![shallow_exports_hash(table, g, t)];
        return Spelled {
            takes,
            ..Default::default()
        };
    }
    let takes_something = spelling == WHAT_IT_TAKES && t.takes_in_all() != (0, 0);
    Spelled {
        names: (t.names.named(spelling).iter())
            .map(|imp| NameRow::of(table, g, t, imp))
            .collect(),
        module: (t.modules.spelled(spelling))
            .map(|row| (stated_name(&row.table).into_owned(), row.public)),
        hidden: t.hidden.has(spelling),
        lacks_rows: t.hidden.lacks_rows(),
        takes: (t.modules.iter().take_while(|_| spelling.is_empty()))
            .chain(t.modules.spelled(spelling))
            .map(|row| &row.table.taken_at)
            .chain(takes_something.then_some(&Default::default()))
            .map(|passes| passes_said(t, passes_held(table, g, passes)))
            .collect(),
        passed_on: (t.modules.iter().filter(|_| spelling.is_empty()))
            .map(|row| {
                (
                    row.spelling.to_string(),
                    stated_name(&row.table).into_owned(),
                    row.public,
                    (t.item_beside(row)).map(|item| crate::incr::stable_name(table, g, item)),
                )
            })
            .collect(),
    }
}

/// The spelling, which no text can write, under which a view says what its module takes ([`Spelled::takes`]).
pub(crate) const WHAT_IT_TAKES: &str = ".";

/// The same for whoever goes through a named block's table: it has no file of its own to state its hash.
pub(crate) const ALL_OF_A_BLOCK: &str = "..";

/// The module or block of the table `t`, as files name it ([`rows::at_the_blank`]).
fn stated_name(t: &ModuleExports) -> std::borrow::Cow<'_, str> {
    match t.block_path() {
        Some(path) => format!("{} {path}", t.home()).into(),
        None => t.module.as_str().into(),
    }
}

/// A spelling of the table `t`, as its file has it.
pub(crate) fn stated_spelling<'s>(t: &ModuleExports, it: &'s str) -> std::borrow::Cow<'s, str> {
    match t.block_path() {
        Some(path) => format!("{path} {it}").into(),
        None => it.into(),
    }
}

/// Every spelling of which the view `t` says something, each once, in order.
pub(crate) fn spellings(t: &ModuleExports) -> std::collections::BTreeSet<&str> {
    (t.names.iter().map(|imp| imp.spelling.as_str()))
        .chain(t.modules.iter().map(|row| row.spelling.characters()))
        .chain(t.hidden.iter())
        // (what it passes on, all together: [`Spelled::passed_on`])
        .chain((!t.modules.is_empty()).then_some(""))
        .chain((t.takes_in_all() != (0, 0)).then_some(WHAT_IT_TAKES))
        .collect()
}

/// [`Header::shown`] of a file of `length` bytes that begins with `head`, if its content hash is `content`. That hash seals the list, so the head is not parsed, and of the rest only
/// the list is read: `piece` gives so many bytes from a place.
pub(crate) fn shown_under(
    content: &str,
    (head, length): (&[u8], u64),
    piece: impl FnOnce(u64, usize) -> Option<Vec<u8>>,
) -> Option<Shown> {
    let (mut lists, mut tables, mut pos) = (Lists::default(), None, 0);
    while pos < head.len() {
        let line = &head[pos..line_end(head, pos)];
        lists.note(line);
        tables = line.strip_prefix(b"--@ exports ").or(tables);
        pos += line.len();
    }
    let (_, whole) = std::str::from_utf8(tables?).ok()?.split_once(' ')?;
    let from = length.checked_sub(lists.shows.checked_add(lists.reads)? as u64)?;
    let list = piece(from, lists.shows)?;
    (content_hash(whole.trim_end_matches('\n'), &list) == content).then_some(())?;
    Some(Shown::of(ReadsIn::decode(&list).ok()?.iter()))
}

// ============================================================================ the header

/// The HEAD of the cached file at `path`: its bytes up to the end of its `--@ head` line, and no more of the file is read
/// than the blocks that hold them. A file that has no such line, as a source-only mark has none, is given whole.
pub fn read_head(path: &std::path::Path) -> std::io::Result<Vec<u8>> {
    head_of(std::fs::File::open(path)?)
}

/// An artifact's header lines, parsed.
#[derive(Clone, Debug, Default)]
pub struct Header {
    /// the lines that any reader of the file goes by
    pub stated: Stated,
    /// the other modules that the module's elaboration looked at
    /// (`--@ saw`, format 23): the owners of what its reads name, and the modules whose tables are led into by a table that
    /// was gone through
    pub saw: Vec<SeenLine>,
    /// what the display took for a module's name while the module was checked, sorted
    /// (`--@ reaches`, format 23; `crate::elab::Table::reach`): all that a module-named read is judged by
    pub reaches: Vec<String>,
    /// whether some read of the module's was found to be nobody's, or its reads were not all recorded
    /// (`--@ unowned`, format 23): then the file is never judged apart from the session ([`Header::asks_more`])
    pub unowned: bool,
    /// the modules whose numbers the elaboration went by (`--@ stands`, format 27; [`Header::order_holds`]): a row for each
    /// group of declarations that went by two or more, least number first, each module by the place of its line
    /// among `imports` and then `saw`
    pub stands: Vec<Vec<u32>>,
    /// the items of other modules of which the display asked how they are written where their whole names would stand, or paths down from
    /// qualifiers above their modules, each with the answer (`--@ written`, format 40; [`Header::written_as_before`])
    pub written: Vec<(String, Option<Spelling>)>,
    /// the modules to which a path of the text led and that could not be had, written as in [`Stated::imports_written`]
    pub not_had: Vec<String>,
    pub asked: Vec<AskedOutside>,
    /// the dotted names of the text that were read as paths (`--@ paths`, format 36). Which modules they lead to is asked of the tree of
    /// `mod` lines as it stands when the file is read
    pub paths: Vec<crate::scope::PathRead>,
    /// what the header is warned of beside `unused` (`--@ warnings`, format 44)
    pub warnings: Vec<crate::scope::HeaderWarning>,
    /// [`crate::session::ModuleReport::tactic_calls`] (`--@ tactics`)
    pub tactic_calls: Option<Vec<TacticCall>>,
    /// the module's declarations that have notes, with them (`--@ notes`, format 14); `None` for a
    /// source-only marker, which has no such line (an artifact without it is refused by
    /// [`Header::parse`])
    pub notes: Option<Vec<NotedDecl>>,
    /// whether [`HeadAlone::its_turn_is_over`] has emptied the lines by which the file is judged
    pub(crate) lines_gone: bool,
    /// once `lines_gone` is set: the modules of the `saw` lines, each followed by a blank
    pub(crate) saw_modules: Box<str>,
}

/// The limits and the arena's room are taken apart with every field named and no `..`: whoever adds a field must say here whether a file states
/// it, or why not.
pub fn made_under(limits: &antt_terms::store::Limits) -> MadeUnder {
    let antt_terms::store::Limits {
        max_bytes,
        // How much stack is left depends on the thread. Code that lets an admitted result depend on it calls `Recorder::limit_felt`, and the module gets no
        // file. A run with less stack can still take a file that it could not have made: a known fault
        stack: _,
        max_steps,
        arena,
    } = *limits;
    let antt_terms::syntax::ArenaCapacity {
        nodes,
        // NOT STATED. Each arena that `antt` itself opens gets these two from its nodes (`ArenaCapacity::with_nodes`), so more nodes is never less of either. A host
        // that sizes them by hand is not held to that: a file made with more room in them can serve its run
        runs: _,
        interned: _,
    } = arena_asked_for(arena);
    MadeUnder {
        steps: max_steps,
        bytes: max_bytes,
        nodes: nodes as u64,
        bytes_alone: false,
    }
}

/// The room of the term arena that the cache goes by: what the caller asked for, or the default. Under an address-space limit a session that asks for none gets less. That is
/// the process's want of memory, to which no file is held.
pub(crate) fn arena_asked_for(
    arena: Option<antt_terms::syntax::ArenaCapacity>,
) -> antt_terms::syntax::ArenaCapacity {
    arena.unwrap_or(antt_terms::syntax::ArenaCapacity::LARGE)
}

/// A `--@ warnings` line's value read back. `None`: it is not a list of `["CoveredName", [start, end], spelling, module, [name, …]]`, each perhaps with a module's name
/// and a truth value behind it, with start ≤ end and a name in each. Whether the places fit the module is [`Header::notes_fit`]'s to say.
pub(crate) fn warnings_of_json(val: &str) -> Option<Vec<crate::scope::HeaderWarning>> {
    let text = |v: &Value| v.as_str().map(str::to_string);
    let one = |v: &Value| {
        let (kind, at, spelling, module, names, through) = match v.as_array()?.as_slice() {
            [kind, at, spelling, module, names] => (kind, at, spelling, module, names, None),
            [kind, at, spelling, module, names, through, rooted] => {
                let through = (text(through)?, rooted.as_bool()?);
                (kind, at, spelling, module, names, Some(through))
            }
            _ => return None,
        };
        if kind.as_str() != Some("CoveredName") {
            return None;
        }
        let [start, end] = at.as_array()?.as_slice() else {
            return None;
        };
        let place = |v: &Value| u32::try_from(v.as_u64()?).ok();
        let (start, end) = (place(start)?, place(end)?);
        let names: Vec<String> = names.as_array()?.iter().map(text).collect::<Option<_>>()?;
        let covered = crate::scope::Covered {
            at: Span { start, end },
            spelling: text(spelling)?,
            module: text(module)?,
            names,
            rooted: through.as_ref().is_some_and(|(_, rooted)| *rooted),
            through: through.map(|(module, _)| module),
        };
        (start <= end && !covered.names.is_empty())
            .then_some(crate::scope::HeaderWarning::Covered(covered))
    };
    let v: Value = serde_json::from_str(val).ok()?;
    v.as_array()?.iter().map(one).collect()
}

/// One of a module's declarations that has notes (remarks that are not errors), with those
/// notes: what an artifact keeps of the module's declaration reports (`--@ notes`), so that a run
/// that LOADS the module can still show them. The spans are bytes of the module's source; the messages are as
/// the session that elaborated the module printed them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotedDecl {
    pub name: String,
    pub kind: crate::report::DeclKind,
    pub span: Span,
    /// each note as its place and its words: `noted`, spelled ([`Note::spelled`])
    pub notes: Vec<(Span, String)>,
    /// the notes as data, each with its kind, as [`crate::session::DeclReport::noted`] had them
    pub noted: Vec<Note>,
}

impl NotedDecl {
    /// The declaration with the notes `noted`.
    pub fn new(
        name: String,
        kind: crate::report::DeclKind,
        span: Span,
        noted: Vec<Note>,
    ) -> NotedDecl {
        NotedDecl {
            name,
            kind,
            span,
            notes: noted.iter().map(Note::spelled).collect(),
            noted,
        }
    }

    /// The declarations among `decls` that have notes, as an artifact keeps them.
    pub fn of(decls: &[crate::session::DeclReport]) -> Vec<NotedDecl> {
        decls
            .iter()
            .filter(|d| !d.noted.is_empty())
            .map(|d| NotedDecl::new(d.name.clone(), d.kind, d.span, d.noted.clone()))
            .collect()
    }

    /// The `--@ notes` line's value for `noted`.
    fn line(noted: &[NotedDecl]) -> String {
        // (from the module's beginning, before which nothing lies)
        let span = |s: Span| {
            s.relative_to(Default::default())
                .map(crate::span::Relative::json)
        };
        Value::Array(
            noted
                .iter()
                .map(|d| {
                    let notes: Vec<Value> = (d.noted.iter())
                        .map(|n| json!([span(n.at), n.kind.key(), n.words()]))
                        .collect();
                    json!([d.name, d.kind.name(), span(d.span), notes])
                })
                .collect(),
        )
        .to_string()
    }

    /// A `--@ notes` line's value read back: the shape is checked here (a list of
    /// `[string, kind, [start, end], [[[start, end], kind of note, string], …]]`, `start ≤ end`, with `[k]` for a place that is a ticket), whether the
    /// places fit the module is [`Header::notes_fit`]'s to say.
    pub(crate) fn parse_line(val: &str) -> Result<Vec<NotedDecl>, String> {
        let span = |v: &Value| -> Option<Span> {
            let at = crate::span::Relative::of_json(v)?.at(Default::default())?;
            (at.start <= at.end).then_some(at)
        };
        let decl = |v: &Value| -> Option<NotedDecl> {
            let [name, kind, at, notes] = v.as_array()?.as_slice() else {
                return None;
            };
            let kind = crate::report::DeclKind::from_name(kind.as_str()?)?;
            let noted = (notes.as_array()?.iter())
                .map(|n| {
                    let [at, kind, message] = n.as_array()?.as_slice() else {
                        return None;
                    };
                    let kind = crate::report::NoteKind::of_key(kind.as_str()?)?;
                    Some(Note::new(span(at)?, kind, message.as_str()?))
                })
                .collect::<Option<Vec<_>>>()?;
            let name = name.as_str()?.to_string();
            Some(NotedDecl::new(name, kind, span(at)?, noted))
        };
        let v: Value = serde_json::from_str(val).map_err(|e| format!("bad notes line: {e}"))?;
        (v.as_array().ok_or("bad notes line: not a list")?.iter())
            .map(|d| {
                decl(d).ok_or_else(|| {
                    let whole = d.to_string();
                    let mut shown: String = whole.chars().take(120).collect();
                    if shown.len() < whole.len() {
                        shown.push('…');
                    }
                    format!(
                        "bad notes line: an entry is not [name, kind, [start, end], [[[start, end], kind of note, message], …]] with known kinds and start ≤ end: {shown}"
                    )
                })
            })
            .collect()
    }
}

/// The whole `--@ notes` line of a checked file whose module has the notes `noted`, with its line break: what [`write`] writes. For a host's test that edits a checked
/// file, so that it need not spell the line's form itself.
pub fn notes_line(noted: &[NotedDecl]) -> String {
    format!("--@ notes {}\n", NotedDecl::line(noted))
}

/// One `--@ asked` line: what a module's check asked of the project or of its host, with the answer. The file is used again only while the answer is the same.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AskedOutside {
    /// a path from the top, and what it means among the mounts ([`antt_text::show::Mounts::meant`])
    Means(String, Option<String>),
    /// a child, by its whole name, and the library that is mounted there
    Mounted(String, String),
    /// a whole name, and the path by which the text writes it ([`antt_text::show::Mounts::written`])
    Written(String, String),
    /// a whole name, and what a mount on its way makes of it ([`antt_text::show::Mounts::below_as_written`])
    Below(String, Option<String>),
    /// a whole name, and whether a mount lies on it at some place of its library ([`antt_text::show::Mounts::cover`])
    Covered(String, bool),
    /// a name, and whether the host gives the module a child of that name
    Given(String, bool),
    /// the host gives the module some child
    SomeGiven,
    /// a variable's name, and whether the project lets a path begin with it
    Begins(String, bool),
}

impl AskedOutside {
    /// The line's words after its key.
    fn words(&self) -> String {
        match self {
            AskedOutside::Means(path, Some(meant)) => format!("means {path} {meant}"),
            AskedOutside::Means(path, None) => format!("means-nothing {path}"),
            AskedOutside::Mounted(child, library) => format!("mounted {child} {library}"),
            AskedOutside::Written(whole, path) => format!("written {whole} {path}"),
            AskedOutside::Below(whole, Some(below)) => format!("below {whole} {below}"),
            AskedOutside::Below(whole, None) => format!("below-nothing {whole}"),
            AskedOutside::Covered(whole, true) => format!("covered {whole}"),
            AskedOutside::Covered(whole, false) => format!("not-covered {whole}"),
            AskedOutside::Given(name, true) => format!("given {name}"),
            AskedOutside::Given(name, false) => format!("not-given {name}"),
            AskedOutside::SomeGiven => "some-given".into(),
            AskedOutside::Begins(name, true) => format!("begins {name}"),
            AskedOutside::Begins(name, false) => format!("begins-not {name}"),
        }
    }

    fn parse(val: &str) -> Option<AskedOutside> {
        Some(match Vec::from_iter(val.split(' '))[..] {
            ["means", path, meant] => AskedOutside::Means(path.into(), Some(meant.into())),
            ["means-nothing", path] => AskedOutside::Means(path.into(), None),
            ["mounted", child, library] => AskedOutside::Mounted(child.into(), library.into()),
            ["written", whole, path] => AskedOutside::Written(whole.into(), path.into()),
            ["below", whole, below] => AskedOutside::Below(whole.into(), Some(below.into())),
            ["below-nothing", whole] => AskedOutside::Below(whole.into(), None),
            ["covered", whole] => AskedOutside::Covered(whole.into(), true),
            ["not-covered", whole] => AskedOutside::Covered(whole.into(), false),
            ["given", name] => AskedOutside::Given(name.into(), true),
            ["not-given", name] => AskedOutside::Given(name.into(), false),
            ["some-given"] => AskedOutside::SomeGiven,
            ["begins", name] => AskedOutside::Begins(name.into(), true),
            ["begins-not", name] => AskedOutside::Begins(name.into(), false),
            _ => return None,
        })
    }

    fn json(&self) -> Value {
        match self {
            AskedOutside::Means(path, meant) => {
                json!({"kind": "means", "name": path, "answer": meant})
            }
            AskedOutside::Mounted(child, it) => {
                json!({"kind": "mounted", "name": child, "answer": it})
            }
            AskedOutside::Written(whole, path) => {
                json!({"kind": "written", "name": whole, "answer": path})
            }
            AskedOutside::Below(whole, below) => {
                json!({"kind": "below", "name": whole, "answer": below})
            }
            AskedOutside::Covered(whole, is) => {
                json!({"kind": "covered", "name": whole, "answer": is})
            }
            AskedOutside::Given(name, is) => json!({"kind": "given", "name": name, "answer": is}),
            AskedOutside::SomeGiven => json!({"kind": "given", "name": null, "answer": true}),
            AskedOutside::Begins(name, does) => {
                json!({"kind": "begins", "name": name, "answer": does})
            }
        }
    }
}

impl Header {
    /// The `--@` lines at the top of `bytes`: an artifact's header ends with its `--@ body N` line
    /// (and exactly N bytes must follow it — a file cut short or grown is refused here, before its
    /// digest is looked at); a source-only mark's ends at the first other line or the end.
    pub fn parse(bytes: &[u8]) -> Result<Header, String> {
        Header::parse_as(bytes, false)
    }

    /// [`Header::parse`], or, with `head_alone`, the same of a file's head by itself ([`HeadAlone::parse`]).
    fn parse_as(bytes: &[u8], head_alone: bool) -> Result<Header, String> {
        Header::default().parsed_on(None, bytes, 0, (head_alone, true))
    }

    /// [`Header::parse`], with an empty interface line: the file's own is not copied ([`Stated::interface_in`]).
    pub(crate) fn but_the_interface(bytes: &[u8]) -> Result<Header, String> {
        Header::default().parsed_on(None, bytes, 0, (false, false))
    }

    /// [`Stated::parsed_on`], with this build's own lines.
    fn parsed_on(
        mut self,
        version: Option<String>,
        bytes: &[u8],
        pos: usize,
        how: (bool, bool),
    ) -> Result<Header, String> {
        let stated = std::mem::take(&mut self.stated);
        self.stated = stated.parsed_on(version, bytes, pos, how, &mut self)?;
        // (a graph holds thousands of heads)
        crate::hash::fit(&mut self.saw);
        crate::hash::fit(&mut self.paths);
        crate::hash::fit(&mut self.asked);
        Ok(self)
    }

    /// Whether `at` is a place of the module, whose source is `src`: a range of that on character boundaries ([`Span::holds_in`]), or a ticket
    /// for which the file has a handle.
    fn is_a_place(&self, src: &str, at: Span) -> bool {
        at.is_a_place_of(src, self.handles.len())
    }

    /// Whether every span of the notes line, of the unused, warnings and tactics lines is a place of the module, whose source is `src`
    /// ([`Header::is_a_place`]). A position is turned into a line and a column by
    /// slicing the source there ([`crate::span::LineMap::line_col`]), which for an offset inside a
    /// character or past the end names another place than the note's (and fails a debug
    /// assertion in a build that has those on). The digest does not say whether they fit: it
    /// says the file is as written, not that its writer was honest or right. `Err` names the
    /// first offset that does not fit; a reader treats the file as it treats a damaged one, and
    /// the writer does not write it ([`write`]).
    pub fn notes_fit(&self, src: &str) -> Result<(), String> {
        // (the byte named: the first of the span's two offsets that is no boundary of the
        // source; a span that ends before it begins is refused where the line is parsed,
        // [`NotedDecl::parse_line`], and should one come here its start is named)
        let misfit = |s: Span| {
            (!self.is_a_place(src, s)).then(|| {
                [s.start, s.end]
                    .into_iter()
                    .find(|&o| !src.is_char_boundary(o as usize))
                    .unwrap_or(s.start)
            })
        };
        let noted = self.notes.as_deref().unwrap_or(&[]);
        let spans = noted
            .iter()
            .flat_map(|d| std::iter::once(d.span).chain(d.noted.iter().map(|n| n.at)))
            .chain(self.unused.iter().copied())
            .chain(self.warnings.iter().map(|w| w.at()))
            .chain(self.tactic_calls.iter().flatten().map(|it| it.at));
        match spans.filter_map(misfit).next() {
            None => Ok(()),
            Some(o) => Err(format!(
                "the notes, unused, warnings or tactics line has a position at byte {o}, which is no position in the module's source"
            )),
        }
    }

    /// Whether every declaration site of the interface line is a place of the module, whose source is `src`
    /// ([`Header::is_a_place`], [`sites_fit`]; a source-only marker has no interface and fits). As
    /// for [`Header::notes_fit`]: a reader treats a file that fails as a damaged one, and the writer
    /// does not write it.
    pub fn sites_fit(&self, src: &str) -> Result<(), String> {
        if self.interface_line.is_some() && self.interface().is_none() {
            return Err("bad interface line".into());
        }
        let Some(iface) = self.interface() else {
            return Ok(());
        };
        sites_fit(iface, Default::default(), &|s: Span| {
            self.is_a_place(src, s)
        })
    }

    /// Whether one of [`Stated::row_spellings`] is `such`. The interface line is long, so the list of what the module shows is asked first: it has every spelling of the whole table.
    pub(crate) fn has_a_row(&self, file: &[u8], such: impl Fn(&str) -> bool) -> bool {
        let all = named_read(true, "");
        let shown = |list: ReadsIn<'_>| {
            let named = (list.iter()).filter(|r| r.kind == crate::records::ReadKind::Named);
            named.filter_map(|r| r.name.strip_prefix(&all)).any(&such)
        };
        if self.part.is_some() {
            let shelved = crate::carried::shelf::Index::of(file, self).shown();
            return self.row_spellings().chain(shelved).any(such);
        }
        let may = self.shows_in(file).map_or(true, shown);
        #[cfg(test)]
        assert!(may || self.intact(file).is_err() || !self.row_spellings().any(&such));
        may && self.row_spellings().any(&such)
    }

    /// [`Stated::parsed_shows`], to look entries up in.
    pub fn shown(&self, file: &[u8]) -> Result<Shown, String> {
        Ok(Shown::of(self.shows_in(file)?.iter()))
    }

    /// The modules that the rows of this view of a file's table denote, by its `interface`.
    pub(crate) fn modules_denoted(
        interface: Option<&Value>,
        seen: Seen,
    ) -> impl Iterator<Item = &str> {
        let rows = interface.and_then(|it| it["modules"].as_array());
        (rows.into_iter().flatten())
            .filter(move |row| seen == Seen::Whole || row[2] != false)
            .filter_map(|row| row[1].as_str())
            .map(|of| rows::at_the_blank(of).map_or(of, |it| it.0))
    }

    /// Why a run with the extensions `enabled` does not use this artifact, or `None` if it has every
    /// extension the file names (the module doc, VALIDITY).
    pub fn not_without(&self, enabled: antt_terms::native::NativeSet) -> Option<String> {
        let x = (self.natives.iter().flatten()).find(|x| !enabled.contains(x))?;
        Some(format!(
            "its artifact needs the native extension `{x}`, which this run has not enabled"
        ))
    }

    /// Whether a cached file's header states holes, read off its first lines without parsing it: a
    /// run without `--allow-holes` goes no further into such a file ([`HOLED_FILE`]).
    pub fn states_holes(bytes: &[u8]) -> bool {
        let mut rest = bytes;
        while rest.starts_with(b"--@ ") && !rest.starts_with(b"--@ body ") {
            let end = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
            if let Some(list) = rest[..end].strip_prefix(b"--@ holes ") {
                return list != b"[]";
            }
            rest = &rest[(end + 1).min(rest.len())..];
        }
        false
    }

    /// Why a run does not use this artifact on account of its holes, or `None`: it has none, or the
    /// run is under `--allow-holes` (the module doc, VALIDITY).
    pub fn not_without_holes(&self, allow_holes: bool) -> Option<String> {
        let n = self.holes_stated();
        (n > 0 && !allow_holes).then(|| {
            format!(
                "its artifact holds {n} declaration(s) with holes, admitted by their signatures, which only a run that allows holes takes"
            )
        })
    }

    /// The reports of the skipped line, by place, their positions held to `src`, the module's source. With [`Header::without_bodies`]'s they are all the rows that a run has of a module
    /// which it takes from this file. `Err`: a reader treats the file as it treats a damaged one.
    pub fn skipped_rows(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        let Some(line) = &self.skipped else {
            return Ok(Vec::new());
        };
        crate::incr::reuse::decode_skipped_over(line, src, self.handles.len())
            .map_err(|why| format!("the skipped line: {why}"))
    }

    /// The reports of the holes line and of the axioms line, by place, their positions held to `src`, the module's source (as
    /// [`Header::notes_fit`] holds the notes'): each of a declaration that the body holds with no body, because it stands in by its
    /// signature or is an axiom. They are all the rows that a run has of a module which it takes from this file. `Err`: a reader treats the file as
    /// it treats a damaged one.
    pub fn without_bodies(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        use crate::incr::reuse::{is_an_axiom, is_of_the_holes_line};
        type Is = fn(&crate::session::DeclReport) -> bool;
        let lines: [(_, &str, Is); 2] = [
            (&self.holes, "holes", is_of_the_holes_line),
            (&self.axioms, "axioms", is_an_axiom),
        ];
        let mut all = Vec::new();
        for (line, called, is_one) in lines {
            let Some(line) = line else { continue };
            all.extend(on_the_line(line, called, is_one, src, self.handles.len())?);
        }
        all.sort_by_key(|d| d.span.start);
        Ok(all)
    }

    /// Why a run under `limits` does not use this artifact, or `None` if the step limit, the byte
    /// budget and the arena's room are no reason (the module doc, VALIDITY).
    pub fn not_for(&self, limits: &antt_terms::store::Limits) -> Option<String> {
        let run = made_under(limits);
        if self.made_under.is_empty() || self.made_under.iter().any(|made| made.within(run)) {
            return None;
        }
        let stated: Vec<String> = (self.made_under.iter().map(|made| made.in_words())).collect();
        Some(format!(
            "its artifact states limits of {}; and this run's, {}, fit none of them",
            stated.join("; or "),
            run.in_words()
        ))
    }

    /// Where a run under `limits` does not use this artifact for its limits ([`Header::not_for`]): the limit that is the reason. It goes by
    /// the entry that the file states last: the steps if they are not the run's, else the arena's room, if it is beyond the run's and the budget is not; else the bytes.
    pub fn wants_more_of(
        &self,
        limits: &antt_terms::store::Limits,
    ) -> Option<crate::elab::error::Limit> {
        use crate::elab::error::Limit;
        self.not_for(limits)?;
        let (made, run) = (self.made_under.last()?, made_under(limits));
        Some(match () {
            () if made.steps != run.steps => Limit::Steps,
            () if made.bytes <= run.bytes && made.nodes > run.nodes => Limit::Arena,
            () => Limit::Bytes,
        })
    }

    /// Whether the reads can be read, and each name of which the module asked whether it is a module's has the answer that `named` gives. These reads alone go by [`Header::reaches`].
    pub(crate) fn names_modules_as(&self, file: &[u8], named: impl Fn(&str) -> bool) -> bool {
        use crate::records::{NAME_TAKEN, ReadKind::ModuleNamed};
        let reads = self.reads_in(file).ok().flatten();
        reads.is_some_and(|reads| {
            (reads.iter()).all(|r| r.kind != ModuleNamed || named(r.name) == (r.hash == NAME_TAKEN))
        })
    }

    /// Whether this artifact may stand for the module now. Same kernel, same source ([`Header::is_of`]); each module on its
    /// `import` and `saw` lines has a file that this run wrote or found valid (`has_file`), as [`write`] asks. Then
    /// [`Header::tables_hold`] and [`Header::reads_hold`] decide.
    /// `Ok`: how many reads were asked, for the cache-debug line.
    pub fn valid_for(
        &self,
        file: &[u8],
        source_hash: &str,
        has_file: impl Fn(&str) -> bool,
        apart: bool,
        to_be_held: impl Fn(&str) -> bool,
        table_of: impl Fn(&str, bool) -> Option<String>,
        stale_read: impl Fn(&ReadsIn<'_>) -> Option<String>,
    ) -> Result<usize, String> {
        self.valid_but_for_reads(source_hash, has_file, to_be_held, table_of)?;
        self.reads_hold(file, apart, &stale_read)
    }

    /// All that [`Header::valid_for`] asks ahead of the reads.
    pub(crate) fn valid_but_for_reads(
        &self,
        source_hash: &str,
        has_file: impl Fn(&str) -> bool,
        to_be_held: impl Fn(&str) -> bool,
        table_of: impl Fn(&str, bool) -> Option<String>,
    ) -> Result<(), String> {
        self.is_of(source_hash)?;
        if let Some(line) = self.imports.iter().find(|line| !has_file(&line.module)) {
            return Err(format!(
                "import {} not loaded from an artifact",
                line.module
            ));
        }
        if let Some(line) = self.saw.iter().find(|line| !has_file(&line.module)) {
            return Err(no_file_of(&line.module));
        }
        self.tables_hold(&to_be_held, &table_of)
    }

    /// The `import` and `saw` lines.
    fn seen(&self) -> impl Iterator<Item = &SeenLine> {
        self.at_its_turn().imports.iter().chain(&self.saw)
    }

    /// Panics if [`HeadAlone::its_turn_is_over`] has let go of the lines that the caller wants.
    fn at_its_turn(&self) -> &Header {
        assert!(
            !self.lines_gone,
            "a fault in antt: a line of a checked file's head was asked for after it was let go"
        );
        self
    }

    /// Whether the modules whose numbers the elaboration went by still stand as they stood ([`Header::stands`]).
    /// `rank_of`: a module's number now. Where conversion meets two definitions of two modules it unfolds first the one
    /// whose module has the greater number, and that can decide what an implicit argument is solved to
    /// and what a comparison costs. A number moves when an import is added or taken away beneath its module, or a
    /// dependency of a library in the project file; no read sees that, and only the order of two numbers
    /// matters.
    pub(crate) fn order_holds(&self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
        let lines: Vec<&SeenLine> = self.seen().collect();
        let rank = |at: &u32| rank_of(&lines.get(*at as usize)?.module);
        (self.stands.iter()).all(|row| {
            let ranks: Option<Vec<u64>> = row.iter().map(rank).collect();
            ranks.is_some_and(|ranks| ranks.windows(2).all(|w| w[0] < w[1]))
        })
    }

    /// Whether each item of [`Header::written`] is still written as it was; `Err`: the first that is not. `now`: how it is written now
    /// ([`crate::elab::around::Around::way_to`]). The answer may stand in the words of a note, which the file keeps. It hangs on the `deps` of the
    /// module's library, on the `mod` lines above the modules that it reaches, and on what imports what among those: no read sees any
    /// of the three.
    pub(crate) fn written_as_before(
        &self,
        now: &impl Fn(&str) -> Option<Spelling>,
    ) -> Result<(), String> {
        let written = &self.at_its_turn().written;
        match written.iter().find(|(name, way)| now(name) != *way) {
            Some((name, _)) => Err(format!(
                "`{}` would now be printed differently in what this file keeps of the module's reports: a library's dependencies, a `mod` line, an import or what another library passes on has changed",
                name.trim_end_matches('.')
            )),
            None => Ok(()),
        }
    }

    fn begins(&self) -> impl Iterator<Item = (&String, bool)> {
        (self.at_its_turn().asked.iter()).filter_map(|it| match it {
            AskedOutside::Begins(name, did) => Some((name, *did)),
            _ => None,
        })
    }

    /// Whether the project answers each [`AskedOutside::Begins`] as it did; `Err`: the first that it does not.
    pub(crate) fn begins_as_before(&self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
        match self.begins().find(|(name, did)| now(name) != *did) {
            Some((name, _)) => Err(format!(
                "a field of the variable `{}` would now be printed differently, because the project's dependencies or mounts have changed",
                crate::names::shown(name)
            )),
            None => Ok(()),
        }
    }

    /// The first questions of [`Header::valid_for`]. `Err`: another kernel, or another source.
    fn is_of(&self, source_hash: &str) -> Result<(), String> {
        if self.kernel != kernel_id() {
            return Err(format!(
                "checked by {}, this is {}",
                self.kernel,
                kernel_id()
            ));
        }
        // (a part is of no text)
        if self.part.is_none() && self.source != source_hash {
            return Err("the source changed".into());
        }
        Ok(())
    }

    /// Why the file cannot be judged APART, that is, by the cached files of the modules that it looked at and with
    /// nothing asked of the session; or `None`: its reads were all recorded and all had owners, the module reaches what
    /// it reached, and every module on its `import` and `saw` lines has a file that this run wrote or found valid
    /// (`has_file`). Then each read that has an owner is held to what that module's file shows ([`shows`]).
    pub(crate) fn asks_more(
        &self,
        has_file: &impl Fn(&str) -> bool,
        reaches: &[String],
        hashed: bool,
    ) -> Option<String> {
        // (of a file whose items are held to what its own step states, such a read is that step's to answer for)
        if self.unowned && !hashed {
            return Some("a read of it is of no module".into());
        }
        if self.reads == ReadsSection::Incomplete {
            return Some("what it looked at is not known".into());
        }
        // (a part has no read that goes by what its module reaches)
        if self.part.is_none() && self.at_its_turn().reaches != reaches {
            return Some("it reaches other libraries".into());
        }
        let fileless = self.seen().find(|line| !has_file(&line.module))?;
        Some(no_file_of(&fileless.module))
    }

    /// Every table that the module's scope check consumed hashes as recorded (`table_of`: a
    /// module's, and whether all its rows). `to_be_held` leaves out the table of a module of which the session has only a part
    /// ([`crate::carried`], THE RULE), or had where the file was written, where the file is a lower step's.
    fn tables_hold(
        &self,
        to_be_held: &impl Fn(&str) -> bool,
        table_of: &impl Fn(&str, bool) -> Option<String>,
    ) -> Result<(), String> {
        let states_one = |line: &&SeenLine| line.tables.iter().any(Option::is_some);
        for line in (self.seen().filter(states_one)).filter(|line| to_be_held(&line.module)) {
            let views = [false, true].into_iter().zip(&line.tables);
            for (whole, seen) in views.filter(|it| it.1.is_some()) {
                let mut now = table_of(&line.module, whole);
                // (the bare word says that the module was a part, and that this view of it was not taken)
                if let (Some(crate::carried::NOTHING), Some(now)) = (seen.as_deref(), &mut now) {
                    now.truncate(crate::carried::NOTHING.len());
                }
                if now != *seen {
                    return Err(format!("module {}'s table changed", line.module));
                }
            }
        }
        Ok(())
    }

    /// The reads section is complete, and `stale_read`
    /// finds none of the recorded reads reading differently now. It is handed all of them, or, if `apart`, those that have an
    /// owner, which it holds to what their owners' files show (no edit of another module moves one that needs no owner,
    /// [`OwnedRead`]). Otherwise it asks them of the session, which holds all that the module reaches. (On either road a lower step's
    /// file that is held to a hash has no read of a part's module asked: [`crate::carried`], THE RULE.)
    /// `Ok`: how many reads were asked.
    fn reads_hold(
        &self,
        file: &[u8],
        apart: bool,
        stale_read: &impl Fn(&ReadsIn<'_>) -> Option<String>,
    ) -> Result<usize, String> {
        let Some(mut reads) = self.reads_in(file)? else {
            return Err("this artifact does not list the module's reads".into());
        };
        if apart {
            reads.keep_the_owned();
        }
        match stale_read(&reads) {
            Some(which) => Err(format!(
                "something that it read has changed: {which} reads differently"
            )),
            None => Ok(reads.len()),
        }
    }
}

/// Says that `module`, on one of the file's `import` or `saw` lines, has no file in this run.
fn no_file_of(module: &str) -> String {
    format!("module {module}, which this module looked at, has no usable cached file in this run")
}

/// The head of an artifact that was read by itself ([`read_head`]), parsed. What stands after the `head` line was not
/// read: the interface, the digest, the body and its stated length. So all that can be had of this is its [`Head`].
#[derive(Clone, Debug)]
pub struct HeadAlone(Header);

impl HeadAlone {
    /// How many bytes of its file the head is.
    pub(crate) fn ends_at(&self) -> usize {
        self.0.body_start
    }

    /// How many bytes of its file stand behind the items.
    pub(crate) fn behind_the_items(&self) -> usize {
        (self.0.directory.saturating_add(self.0.shows)).saturating_add(self.0.reads.bytes())
    }

    /// How long the head is, and [`seal_of`] the file. `kept`: the head's bytes, or those lines alone.
    pub(crate) fn by_its_seal(&self, kept: &[u8]) -> (usize, Box<[u8]>) {
        (self.ends_at(), seal_of(kept).unwrap_or(kept).into())
    }

    /// From the head's bytes: the lines up to the `head` line, and nothing after it. It is held to all that
    /// [`Header::parse`] asks and that does not go by the interface, the digest or the body. A source-only mark has no
    /// head line: it is given whole, and parsed whole.
    pub fn parse(head: &[u8]) -> Result<HeadAlone, String> {
        Header::parse_as(head, true).map(HeadAlone)
    }

    pub fn head(&self) -> Head<'_> {
        Head(&self.0)
    }

    /// Whether [`HeadAlone::its_turn_is_over`] has been called.
    pub(crate) fn lacks_lines(&self) -> bool {
        self.0.lines_gone
    }

    /// Lets go of the long lines by which a file is judged. Whoever opens the module, or judges the file after all, parses it anew.
    pub(crate) fn its_turn_is_over(&mut self) {
        let it = &mut self.0;
        (it.stated.imports, it.stated.imports_written, it.reaches) = Default::default();
        (it.not_had, it.asked) = Default::default();
        (it.stands, it.paths, it.stated.walked) = Default::default();
        let saw = std::mem::take(&mut it.saw);
        if !saw.is_empty() {
            let words = Vec::from_iter(saw.iter().flat_map(|line| [&*line.module, " "]));
            it.saw_modules = words.concat().into();
        }
        // (these stay, for [`Head::written_otherwise`]: few files have one)
        it.written.retain(|(_, way)| way.is_some());
        crate::hash::fit(&mut it.written);
        it.lines_gone = true;
    }

    /// Lets go of the names on the `saw` lines too, once the caller holds those modules by number.
    pub(crate) fn forgets_what_it_saw(&mut self) {
        self.0.saw_modules = Default::default();
    }

    /// Whether `file` begins with the head that this was parsed from. `kept`: that head's bytes, or [`seal_of`] them.
    pub(crate) fn begins(&self, kept: &[u8], file: &[u8]) -> bool {
        file.len() >= self.0.body_start && file.starts_with(kept)
    }

    /// What [`Header::parse`] makes of the whole file `bytes`, which begins with the head that this was parsed from: the head's lines are not read a
    /// second time, unless they were let go.
    pub(crate) fn with_the_rest(self, bytes: &[u8]) -> Result<Header, String> {
        let len = self.0.body_start;
        match self.0.head.is_some() && !self.0.lines_gone {
            // (a head that parsed is of this build's format)
            true => (self.0).parsed_on(Some(FORMAT.to_string()), bytes, len, (false, true)),
            // (a source-only mark has no head line, and was parsed whole)
            false => Header::parse(bytes),
        }
    }
}

impl Header {
    /// What its `head` line seals.
    pub fn head(&self) -> Head<'_> {
        Head(self)
    }

    /// Of a file that was read whole, `bytes`, its head alone: the bytes that [`read_head`] gives, and what [`HeadAlone::parse`] makes of
    /// them. For a run that has done with the rest: the interface line, which is by far the longest, what was parsed of it, and the
    /// body.
    ///
    /// # Panics
    /// Of a source-only mark, which has no head line.
    pub(crate) fn cut_to_head(mut self, mut bytes: Vec<u8>) -> (Vec<u8>, HeadAlone) {
        let end = self.head().ends_at(&bytes);
        bytes.truncate(end);
        crate::hash::fit(&mut bytes);
        let it = &mut self.stated;
        (it.interface_line, it.digest, it.body_start) = (None, None, end);
        it.interface = Default::default();
        (bytes, HeadAlone(self))
    }
}

impl OwnLines for Header {
    fn take(&mut self, key: &str, val: &str, line: &str) -> Result<(), String> {
        let h = self;
        match key {
            "saw" => {
                (h.saw).push(SeenLine::parse(val).ok_or_else(|| format!("bad {key} line: {line}"))?)
            }
            "stands" => h.stands.push(
                (val.split_ascii_whitespace()
                    .map(str::parse)
                    .collect::<Result<_, _>>())
                .map_err(|e| format!("bad stands line: {e}"))?,
            ),
            "written" => {
                let applying = |way: &[&str; 3]| {
                    let [module, rest] = [way[0], way[1]].map(str::to_string);
                    let gives = antt_text::show::Gives::read(way[2])?;
                    Some(antt_text::show::Applying {
                        module,
                        rest,
                        gives,
                    })
                };
                let read = match val.split(' ').collect::<Vec<_>>()[..] {
                    [name, "="] => Some((name, None)),
                    [name, "-", ref ways @ ..] if let (ways, []) = ways.as_chunks() => {
                        let ways = ways.iter().map(applying).collect::<Option<_>>();
                        ways.map(|ways| (name, Some(Spelling::OutOfReach(ways))))
                    }
                    [name, text] => Some((name, Some(Spelling::Through(text.into())))),
                    _ => None,
                };
                let (name, way) = read.ok_or_else(|| format!("bad written line: {line}"))?;
                h.written.push((name.to_string(), way));
            }
            "reaches" => h.reaches = val.split_ascii_whitespace().map(String::from).collect(),
            "unowned" => h.unowned = true,
            "not-had" => h.not_had = val.split_ascii_whitespace().map(String::from).collect(),
            "asked" => (h.asked)
                .push(AskedOutside::parse(val).ok_or_else(|| format!("bad asked line: {line}"))?),
            "paths" => {
                let words: Vec<&str> = val.split_ascii_whitespace().collect();
                let place = |w: &str| w.parse::<u32>().map_err(|e| format!("bad paths line: {e}"));
                // (one line, of four words for each name)
                if !words.len().is_multiple_of(4) || !h.paths.is_empty() {
                    return Err(format!("bad paths line: {line}"));
                }
                for row in words.chunks(4) {
                    h.paths.push(crate::scope::PathRead {
                        names: row[0].to_string(),
                        at: crate::span::Span {
                            start: place(row[1])?,
                            end: place(row[2])?,
                        },
                        rooted: match row[3] {
                            "p" => true,
                            "w" => false,
                            _ => return Err(format!("bad paths line: {line}")),
                        },
                        after_a_refusal: false,
                    });
                }
            }
            "tactics" => {
                let read = TacticCall::read(val).filter(|_| h.tactic_calls.is_none());
                let read = read.ok_or_else(|| format!("bad tactics line: {line}"))?;
                h.tactic_calls = Some(read);
            }
            "warnings" => {
                if !h.warnings.is_empty() {
                    return Err(format!("bad warnings line: {line}"));
                }
                h.warnings =
                    warnings_of_json(val).ok_or_else(|| format!("bad warnings line: {line}"))?;
            }
            "notes" if h.notes.is_some() => return Err("two notes lines".into()),
            "notes" => h.notes = Some(NotedDecl::parse_line(val)?),
            other => return Err(format!("unknown header key {other}")),
        }
        Ok(())
    }

    fn lacks(&self) -> Option<&'static str> {
        self.notes.is_none().then_some("notes")
    }
}

impl std::ops::Deref for Header {
    type Target = Stated;
    fn deref(&self) -> &Stated {
        &self.stated
    }
}

impl std::ops::DerefMut for Header {
    fn deref_mut(&mut self) -> &mut Stated {
        &mut self.stated
    }
}

/// What the `head` line of an artifact seals, which is every header line but the interface line: of a whole [`Header`], or
/// of a [`HeadAlone`]. It is all that a run reads of a file while it builds the graph. It offers those of the lines
/// that a run asks for by themselves, and the questions that go by the head alone. What goes by the rest of a file is asked of a `Header`, which only a whole file gives:
/// so where a head alone was read, such a question does not compile.
#[derive(Clone, Copy, Debug)]
pub struct Head<'a>(&'a Header);

/// Each returns the [`Header`] field of the same name.
impl<'a> Head<'a> {
    /// Where the head ends in `bytes`, the file or its head.
    pub(crate) fn ends_at(self, bytes: &[u8]) -> usize {
        let (_, at) = (self.0.head.as_ref()).expect("a file with a body has a head line");
        let line = bytes[*at..].iter().position(|&b| b == b'\n');
        at + line.expect("the line ends") + 1
    }

    pub(crate) fn seal(self) -> &'a str {
        &self.0.seal
    }
    pub fn kernel(self) -> &'a str {
        &self.0.kernel
    }
    pub(crate) fn passes(self) -> &'a [Row] {
        &self.0.passes
    }
    pub fn module(self) -> &'a str {
        &self.0.module
    }
    pub fn library(self) -> &'a str {
        &self.0.library
    }
    pub fn source(self) -> &'a str {
        &self.0.source
    }
    pub fn imports(self) -> &'a [SeenLine] {
        &self.0.at_its_turn().imports
    }
    pub fn saw(self) -> &'a [SeenLine] {
        &self.0.at_its_turn().saw
    }
    /// The modules on those lines, which are kept when the lines are let go, until [`HeadAlone::forgets_what_it_saw`].
    pub(crate) fn saw_modules(self) -> impl Iterator<Item = &'a str> {
        let lines = self.0.saw.iter().map(|line| &*line.module);
        lines.chain(self.0.saw_modules.split_terminator(' '))
    }
    pub fn reaches(self) -> &'a [String] {
        &self.0.at_its_turn().reaches
    }
    pub fn part(self) -> Option<u64> {
        self.0.part
    }
    pub fn over_parts(self) -> bool {
        self.0.over_parts
    }
    pub fn walked(self) -> &'a [crate::scope::Walked] {
        &self.0.at_its_turn().walked
    }
    pub fn paths(self) -> &'a [crate::scope::PathRead] {
        &self.0.at_its_turn().paths
    }
    pub fn unused(self) -> &'a [Span] {
        &self.0.unused
    }
    pub fn tactic_calls(self) -> Option<&'a [TacticCall]> {
        self.0.tactic_calls.as_deref()
    }
    pub fn warnings(self) -> &'a [crate::scope::HeaderWarning] {
        &self.0.warnings
    }
    pub fn handles(self) -> &'a [crate::span::Handle] {
        &self.0.handles
    }
    pub fn rests_on(self) -> &'a [crate::session::RestedOn] {
        self.0.rests_on.as_deref().unwrap_or_default()
    }
    pub fn content(self) -> &'a str {
        &self.0.content
    }
    pub fn tables(self) -> &'a [String; 2] {
        &self.0.tables
    }
    pub fn imports_written(self) -> Option<&'a [String]> {
        self.0.at_its_turn().imports_written.as_deref()
    }
    pub fn not_had(self) -> &'a [String] {
        &self.0.at_its_turn().not_had
    }
    pub fn asked(self) -> &'a [AskedOutside] {
        &self.0.at_its_turn().asked
    }
    pub fn declarations(self) -> usize {
        self.0.declarations
    }
    pub fn items(self) -> usize {
        self.0.items
    }
    pub fn made_under(self) -> &'a [MadeUnder] {
        &self.0.made_under
    }
    pub fn natives(self) -> Option<&'a [String]> {
        self.0.natives.as_deref()
    }
    pub fn notes(self) -> Option<&'a [NotedDecl]> {
        self.0.notes.as_deref()
    }
    pub fn refused(self) -> &'a [String] {
        &self.0.refused
    }
    pub fn source_only(self) -> bool {
        self.0.source_only
    }
    pub fn why(self) -> &'a str {
        &self.0.why
    }
}

/// Each asks the [`Header`] method of the same name.
impl Head<'_> {
    pub fn head_intact(self, bytes: &[u8]) -> Result<(), String> {
        self.0.head_intact(bytes)
    }
    pub fn notes_fit(self, src: &str) -> Result<(), String> {
        self.0.notes_fit(src)
    }
    pub fn without_bodies(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        self.0.without_bodies(src)
    }
    pub fn skipped_rows(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        self.0.skipped_rows(src)
    }
    pub fn in_part(self) -> bool {
        self.0.in_part()
    }
    pub fn not_without(self, enabled: antt_terms::native::NativeSet) -> Option<String> {
        self.0.not_without(enabled)
    }
    pub fn not_without_holes(self, allow_holes: bool) -> Option<String> {
        self.0.not_without_holes(allow_holes)
    }
    /// Whether a goal on its holes line was only counted.
    pub(crate) fn counts_goals(self) -> bool {
        (self.0.holes.as_ref()).is_some_and(crate::incr::reuse::counts_goals)
    }
    /// Whether the file tells of a declaration with holes.
    pub(crate) fn states_holes(self) -> bool {
        self.0.holes_stated() > 0
    }
    pub fn not_for(self, limits: &antt_terms::store::Limits) -> Option<String> {
        self.0.not_for(limits)
    }
    /// Whether each line that serves a run under `limits` says `alone`.
    pub(crate) fn serves_these_bytes_alone(self, limits: &antt_terms::store::Limits) -> bool {
        let run = made_under(limits);
        let mut lines = self.made_under().iter().filter(|made| made.within(run));
        lines.next().is_some_and(|it| it.bytes_alone) && lines.all(|it| it.bytes_alone)
    }
    pub fn wants_more_of(
        self,
        limits: &antt_terms::store::Limits,
    ) -> Option<crate::elab::error::Limit> {
        self.0.wants_more_of(limits)
    }
    pub(crate) fn order_holds(self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
        self.0.order_holds(rank_of)
    }
    /// Whether [`Header::written_as_before`] has anything to ask.
    pub(crate) fn asks_how_items_are_written(self) -> bool {
        !self.0.at_its_turn().written.is_empty()
    }
    pub(crate) fn asks_the_project(self) -> bool {
        self.0.begins().next().is_some()
    }
    pub(crate) fn begins_as_before(self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
        self.0.begins_as_before(now)
    }
    /// The items of [`Header::written`] that are written through another module, or as a mark, each with its way.
    pub(crate) fn written_otherwise(self) -> Vec<(String, Spelling)> {
        let written = self.0.written.iter();
        (written.filter_map(|(name, way)| Some((name.clone(), way.clone()?)))).collect()
    }
    pub(crate) fn written_as_before(
        self,
        now: &impl Fn(&str) -> Option<Spelling>,
    ) -> Result<(), String> {
        self.0.written_as_before(now)
    }
    pub(crate) fn asks_more(
        self,
        has_file: &impl Fn(&str) -> bool,
        reaches: &[String],
        hashed: bool,
    ) -> Option<String> {
        self.0.asks_more(has_file, reaches, hashed)
    }
    /// Whether the file's reads were all recorded and all had owners: the first two of what [`Header::asks_more`] asks.
    pub(crate) fn knows_what_it_read(self) -> bool {
        !self.0.unowned && self.0.reads != ReadsSection::Incomplete
    }
}

/// One entry of a checked file's reads, or (`shown`) of the list of what its module shows, for [`Header::json`]. A [`crate::records::Read`] has one name and one
/// hash, whatever its kind. For some kinds the name is several things with a blank between, and the hash is no hash but an answer or a number
/// ([`crate::records::ReadKind`] says which). Here each thing has a key of its own, by the kind, so that no reader need cut a name or know a constant. `Err`: the
/// entry is not as its kind's entries are made.
fn entry_json(r: &crate::records::Read, shown: bool) -> Result<Value, String> {
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    let damaged = || {
        let (kind, hash) = (r.kind.word(), r.hash.to_hex());
        format!(
            "damaged: an entry of the kind {kind} has the name `{}` and the hash {hash}",
            r.name
        )
    };
    let mut o = json!({"kind": r.kind.word()});
    // what it is an entry of
    match r.kind {
        // (put together by [`named_read`])
        ReadKind::Named => {
            let (view, spelling) = r.name.split_once(' ').ok_or_else(damaged)?;
            if !matches!(view, "all" | "pub") {
                return Err(damaged());
            }
            (o["view"], o["spelling"]) = (view.into(), spelling.into());
        }
        ReadKind::ConShared => {
            let (sort, constructor) = r.name.split_once(' ').ok_or_else(damaged)?;
            (o["sort"], o["constructor"]) = (sort.into(), constructor.into());
        }
        ReadKind::Standing => o["names"] = r.name.split(' ').collect(),
        ReadKind::Scope
        | ReadKind::Iface
        | ReadKind::Body
        | ReadKind::NameTaken
        | ReadKind::ModuleNamed
        | ReadKind::Brought
        | ReadKind::HeaderBrings
        | ReadKind::Instances
        | ReadKind::BeginsAPath
        | ReadKind::Entails
        | ReadKind::RestsOn => o["name"] = (&*r.name).into(),
    }
    // what was read of it
    match r.kind {
        ReadKind::NameTaken
        | ReadKind::ModuleNamed
        | ReadKind::HeaderBrings
        | ReadKind::BeginsAPath => {
            if r.hash != NAME_TAKEN && r.hash != NAME_FREE {
                return Err(damaged());
            }
            o["answer"] = (r.hash == NAME_TAKEN).into();
        }
        // (the definition's place among its module's: [`shows`])
        ReadKind::Standing if shown => {
            let mut first = [0; 8];
            first.copy_from_slice(&r.hash.0[..8]);
            let place = u64::from_be_bytes(first);
            if antt_text::digest::rank_read(place) != r.hash {
                return Err(damaged());
            }
            o["place"] = place.into();
        }
        // (the read holds while the definitions stand in this order: there is nothing more to it)
        ReadKind::Standing if r.hash != NAME_TAKEN => return Err(damaged()),
        ReadKind::Standing => {}
        // (`null`: the view said nothing of the spelling; the item rests on no axiom)
        ReadKind::Named | ReadKind::RestsOn => {
            o["hash"] = (r.hash != NAME_FREE).then(|| r.hash.to_hex()).into()
        }
        ReadKind::Scope
        | ReadKind::Iface
        | ReadKind::Body
        | ReadKind::ConShared
        | ReadKind::Instances
        | ReadKind::Entails
        | ReadKind::Brought => o["hash"] = r.hash.to_hex().into(),
    }
    Ok(o)
}

impl Header {
    /// The checked file as one JSON object, for a program that does not link this crate: `antt print --json` prints it, and
    /// `docs/tooling.md` ("A checked file as JSON") names each key. `file`: the whole file's bytes, whose header this is ([`Header::parse`]).
    ///
    /// Nothing is given of a checked file that is not as it was written: it is checked against its `digest` line ([`Stated::intact`]), the list of what the module
    /// shows against the content hash ([`Stated::parsed_shows`]), and the reads against their stated number ([`Stated::parsed_reads`]). A source-only mark has no
    /// checksum, and is checked for its four lines alone. `Err` says what is wrong. Whether a place fits the module's source is not asked: the source is not at hand.
    ///
    /// The header is taken apart with every field named and no `..`. So whoever gives the format a new line must say here what the object gives of
    /// it, or why it gives nothing.
    pub fn json(&self, file: &[u8]) -> Result<Value, String> {
        let Header {
            stated,
            saw,
            reaches,
            unowned,
            stands,
            written,
            not_had,
            asked,
            paths,
            warnings,
            tactic_calls,
            notes,
            lines_gone: _,
            saw_modules: _,
        } = self;
        let Stated {
            kernel,
            module,
            library,
            source,
            imports,
            part,
            content,
            tables,
            over_parts,
            passes,
            shows: shows_bytes,
            reads: reads_section,
            imports_written,
            declarations,
            items,
            directory,
            made_under,
            natives,
            walked,
            unused,
            handles,
            holes,
            axioms,
            rests_on,
            skipped,
            refused,
            // (read through [`Stated::interface`])
            interface_line,
            interface: _,
            head,
            seal,
            digest,
            source_only,
            why,
            body_start,
        } = stated;
        // (what follows cuts `file` by the lengths that the header states)
        let stated = (body_start.checked_add(*shows_bytes))
            .and_then(|so_far| so_far.checked_add(reads_section.bytes()))
            .and_then(|so_far| so_far.checked_add(*directory));
        if stated.is_none_or(|stated| file.len() < stated) {
            return Err("damaged: the header states more bytes than the file has".into());
        }
        // (Held in every build: were a kind of line to come without its row in the table, the object would leave out something that the file states, and nobody
        // would see it. No test can draw this today: a line that [`Header::parse`] does not know is refused there.)
        let mut kinds: Vec<&[u8]> = Vec::new();
        for line in file[..*body_start].split(|&b| b == b'\n') {
            let word =
                (line.strip_prefix(b"--@ ")).and_then(|rest| rest.split(|&b| b == b' ').next());
            let has_a_key = |word: &[u8]| LINE_KEYS.iter().any(|(kind, _)| kind.as_bytes() == word);
            if !line.is_empty() && !word.is_some_and(has_a_key) {
                return Err(format!(
                    "a fault in antt: the header line `{}` has no key in artifact::LINE_KEYS",
                    String::from_utf8_lossy(&line[..line.len().min(40)])
                ));
            }
            kinds.extend(word);
        }
        let written_by_this_build = *kernel == kernel_id();
        // A mark has no checksum. It is written whole, as four lines and nothing more (`crate::session`, `marker_text`), so one that was cut short, or that holds
        // anything else, is told by that. A byte that was changed inside a line is not seen.
        if *source_only {
            let whole: [&[u8]; 4] = [b"antt-source-only", b"kernel", b"source", b"why"];
            if kinds != whole || *body_start != file.len() || !file.ends_with(b"\n") {
                return Err("damaged: a source-only mark is four lines, which state the format, the kernel, the source and why, and this is not".into());
            }
            return Ok(json!({
                "format": FORMAT,
                "kind": "source-only",
                "kernel": kernel,
                "kernel_parts": kernel_parts(kernel),
                "written_by_this_build": written_by_this_build,
                "source": source,
                "why": why,
            }));
        }
        self.intact(file)?;
        let place = |at: Span| match at.placed() {
            crate::span::Placed::Ticket(k) => match handles.get(k as usize) {
                Some(handle) => Ok(json!({"handle": handle.0})),
                None => Err(format!(
                    "damaged: a place is ticket {k}, and the file has {} handle(s)",
                    handles.len()
                )),
            },
            crate::span::Placed::Written | crate::span::Placed::Nowhere => {
                Ok(json!({"bytes": [at.start, at.end]}))
            }
        };
        let places = |all: &[Span]| {
            all.iter()
                .map(|at| place(*at))
                .collect::<Result<Vec<_>, _>>()
        };
        let two = |[outside, whole]: [Option<&str>; 2]| json!({"pub": outside, "all": whole});
        let seen = |lines: &[SeenLine]| -> Vec<Value> {
            (lines.iter())
                .map(|l| json!({"module": l.module, "tables": two(l.tables.each_ref().map(Option::as_deref))}))
                .collect()
        };
        let lines: Vec<&SeenLine> = self.seen().collect();
        let stands = (stands.iter())
            .map(|row| {
                (row.iter())
                    .map(|at| lines.get(*at as usize).map(|l| l.module.as_str()))
                    .collect::<Option<Vec<&str>>>()
            })
            .collect::<Option<Vec<_>>>()
            .ok_or("damaged: a stands line names a line that the file does not have")?;
        let written = (written.iter())
            .map(|(item, way)| match way {
                None => Ok(json!({"item": item, "how": "by-that-name"})),
                Some(Spelling::OutOfReach(ways)) => {
                    let way = |it: &antt_text::show::Applying| json!({"module": it.module, "names": it.rest, "gives": it.gives.to_string()});
                    let ways = Vec::from_iter(ways.iter().map(way));
                    Ok(json!({"item": item, "how": "out-of-reach", "applying": ways}))
                }
                Some(Spelling::Through(text)) => {
                    Ok(json!({"item": item, "how": "through", "text": &**text}))
                }
                Some(other) => Err(format!(
                    "a written line of `{item}` that no file states: {other:?}"
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        // The declarations that the body holds with no body, as the two lines report them: what a reader of any build can go by, and beside it each report as the
        // file has it, so that nothing of the line is left out. (That is in the writing build's own form: [`FORMAT`].)
        type Is = fn(&crate::session::DeclReport) -> bool;
        let without_a_body =
            |line: &Option<crate::records::ReportJson>, called: &str, is_one: Is| {
                let line = line.as_ref().ok_or_else(|| format!("no {called} line"))?;
                let reports = crate::incr::reuse::decode_reports_unplaced(line)
                    .map_err(|why| format!("the {called} line: {why}"))?;
                if let Some(d) = reports.iter().find(|d| !is_one(d)) {
                    return Err(format!(
                        "the {called} line lists `{}`, whose report does not belong on that line",
                        d.name
                    ));
                }
                // (the decoder gives one report for each entry of the line, in its order)
                let written = line.0.as_array().cloned().unwrap_or_default();
                Ok(reports.into_iter().zip(written).collect::<Vec<_>>())
            };
        let holes = without_a_body(holes, "holes", crate::incr::reuse::is_of_the_holes_line)?;
        let holes = (holes.into_iter())
            .map(|(d, report)| {
                let goals = (d.goals.iter())
                    .map(|g| Ok(json!({"name": g.name, "span": place(g.span)?})))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "goals": goals, "report": report}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let axioms = without_a_body(axioms, "axioms", crate::incr::reuse::is_an_axiom)?;
        let axioms = (axioms.into_iter())
            .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "report": report})))
            .collect::<Result<Vec<_>, String>>()?;
        let skipped = match skipped {
            None => Vec::new(),
            Some(line) => {
                let written = line.0.as_array().cloned().unwrap_or_default();
                let reports = crate::incr::reuse::decode_skipped_unplaced(line)
                    .map_err(|why| format!("the skipped line: {why}"))?;
                (reports.into_iter().zip(written))
                    .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "depends_on_unadmitted": d.depends_on_unadmitted, "report": report})))
                    .collect::<Result<Vec<_>, String>>()?
            }
        };
        let notes = (notes.iter().flatten())
            .map(|d| {
                let notes = (d.noted.iter())
                    .map(|n| Ok(json!({"span": place(n.at)?, "kind": n.kind.key(), "message": n.words()})))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "notes": notes}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let walked = (walked.iter())
            .map(|w| {
                let by = match w.by {
                    crate::scope::Led::ByName => "name",
                    crate::scope::Led::ByAnItem => "item",
                };
                Ok(json!({"module": &*w.module, "span": place(w.at)?, "by": by}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let paths = (paths.iter())
            // (`after_a_refusal`: a checked file does not state it)
            .map(|p| Ok(json!({"written": p.names, "span": place(p.at)?, "rooted": p.rooted})))
            .collect::<Result<Vec<_>, String>>()?;
        let warnings = (warnings.iter())
            .map(|w| match w {
                crate::scope::HeaderWarning::Covered(c) => {
                    let mut entry = json!({
                        "kind": w.kind(),
                        "span": place(c.at)?,
                        "spelling": c.spelling,
                        "module": c.module,
                        "names": c.names,
                    });
                    if let Some(through) = &c.through {
                        entry["through"] = json!(through);
                        entry["rooted"] = json!(c.rooted);
                    }
                    Ok(entry)
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        let interface = match (interface_line, self.interface()) {
            (None, _) => Value::Null,
            (Some(_), Some(interface)) => interface.clone(),
            (Some(_), None) => return Err("damaged: the interface line is no JSON".into()),
        };
        let of_a_part = (part.map(|_| crate::carried::rows_held(self, file))).transpose()?;
        let rows = (of_a_part.as_ref()).or_else(|| interface.get("globals")?.as_array());
        let holds = Vec::from_iter(rows.into_iter().flatten().filter_map(declared_json));
        let names = names_json(&interface, module);
        let shows = (self.parsed_shows(file)?.iter())
            .map(|shown| entry_json(shown, true))
            .collect::<Result<Vec<_>, _>>()?;
        let reads = (self.parsed_reads(file)?)
            .map(|reads| {
                (reads.iter())
                    .map(|r| {
                        let mut o = entry_json(&r.read, false)?;
                        o["owner"] = json!(r.owner.as_deref());
                        Ok(o)
                    })
                    .collect::<Result<Vec<_>, String>>()
            })
            .transpose()?;
        let items_body = self.items_body(file);
        // (SHA-256 of the bytes and of nothing else, as any tool makes it. [`sha256`], by which the file's own hashes are made, puts the length before them.)
        let mut plain = antt_text::hash::Sha256::new();
        plain.update(items_body);
        // (a part is of no text, and does not state its module's table: `crate::carried`)
        let whole = part.is_none();
        // (by itself: the macro's depth of recursion goes by the number of keys)
        let sections = json!({
            "header": body_start,
            "items": items_body.len(),
            // (the last bytes of "items")
            "directory": directory,
            "shows": shows_bytes,
            "reads": reads_section.bytes(),
        });
        let mut object = json!({
            "format": FORMAT,
            "kind": if whole { "module" } else { "part" },
            "kernel": kernel,
            "kernel_parts": kernel_parts(kernel),
            "written_by_this_build": written_by_this_build,
            "module": module,
            "library": library,
            "source": whole.then_some(source),
            "part": part,
            "content": as_the_file_states(content),
            "tables": whole.then(|| two(tables.each_ref().map(|t| Some(t.as_str())))),
            "imports": seen(imports),
            "saw": seen(saw),
            "stands": stands,
            "written": written,
            "reaches": reaches,
            "unowned": unowned,
            "over_parts": over_parts,
            "imports_written": imports_written,
            "declarations": declarations,
            "items": items,
            "made_under": made_under.iter().map(|m| json!({"steps": m.steps, "memory_bytes": m.bytes, "memory_bytes_alone": m.bytes_alone, "arena_nodes": m.nodes})).collect::<Vec<_>>(),
            "natives": natives,
            "walked": walked,
            "paths": paths,
            "unused_use": places(unused)?,
            "header_warnings": warnings,
            "handles": handles.iter().map(|h| h.0).collect::<Vec<_>>(),
            "holes": holes,
            "axioms": axioms,
            "rests_on": rests_on.iter().flatten().map(|a| json!({"module": a.module, "name": a.name})).collect::<Vec<_>>(),
            "notes": notes,
            "seal": seal,
            "head": head.as_ref().map(|(sum, _)| sum),
            "digest": digest,
            "interface": interface,
            // (the items themselves are not given: `antt print` lists them. By these two a reader sees whether two files hold the same)
            "items_sha256": format!("sha256:{}", plain.finish().to_hex()),
            "sections": sections,
            "shows": shows,
            "reads": reads,
        });
        // (by themselves, for the macro's depth; and not "refused": by that key `antt print --json` tells the line of a file that it could not read)
        object["skipped_declarations"] = json!(skipped);
        object["refused_declarations"] = json!(refused);
        let call = |it: &TacticCall| {
            Ok(
                json!({"declaration": it.declaration, "tactic": it.tactic, "in_an_abstract_body": it.in_an_abstract_body, "span": place(it.at)?}),
            )
        };
        let calls = |all: &Vec<_>| all.iter().map(call).collect::<Result<Value, String>>();
        object["tactic_calls"] = json!(tactic_calls.as_ref().map(calls).transpose()?);
        object["not_had"] = json!(not_had);
        object["asked"] = asked.iter().map(AskedOutside::json).collect();
        for (key, gives) in [("passes", false), ("applies", true)] {
            let rows = passes.iter().filter(|row| row.gives.is_some() == gives);
            let rows = rows.filter_map(|it| {
                let (name, module) = it.whole()?;
                let mut row = json!({"spelling": it.spelling, "name": &**name, "pub": it.public, "module": module});
                it.gives.iter().for_each(|it| row["gives"] = json!(it));
                Some(row)
            });
            object[key] = rows.collect();
        }
        let covers = passes.iter().filter(|row| row.whole().is_none());
        object["covers"] =
            (covers.map(|it| json!({"text": it.spelling, "pub": it.public}))).collect();
        object["holds"] = json!(holds);
        object["names"] = json!(names);
        Ok(object)
    }
}

/// How an artifact was found valid ([`Header::valid_for`]): the tables that its scope check consumed are as recorded, and
/// the `reads` recorded reads that were asked still hold, so what the module saw of other modules is unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Validity {
    /// the module was loaded: at its own turn, every read having been asked of the session; or later in the run, having
    /// first been left unopened
    Loaded { reads: usize },
    /// each read that has an owner was held to what its owner's file shows, and the module was left UNOPENED: nothing of the
    /// file's body was decoded or admitted (`crate::session::CheckOptions::session_wanted`)
    Unopened { reads: usize },
    /// The module STANDS AS JUDGED: this run did not visit it. It was a root of the check, a text over a file below or a part, or its plug-in lets it stand ([`crate::plugin::Plugin::stands_below`]); an earlier run took it from a valid checked file or made it from source and wrote one, and neither it nor anything that it
    /// reaches is other than that run saw it (`crate::judged`). Of its file (a part has none) only the length and the seal were looked at; and the head, for a module above it that was judged. What the report says of the module's check is what the record says; a text and a path, where it
    /// has them, are this run's. A root above an edit also stands so, if nothing that it read has moved.
    StandsAsJudged,
}

impl Validity {
    /// Whether the module was left unopened: nothing of its items was decoded, and nothing admitted.
    pub fn unopened(self) -> bool {
        matches!(self, Validity::Unopened { .. } | Validity::StandsAsJudged)
    }
}

/// What a run says of a module without opening it, as the module's line in the record of what was judged keeps it (`crate::judged`). First the values of eight lines of
/// the head of its checked file, word for word: `notes`, `unused`, `warnings`; `handles`, by which a place that is a ticket is told; `axioms`; `rests-on`; `skipped`; and `holes`, which
/// only a line of the record of the runs under `--allow-holes` has. Then, in such a line, what no file holds: which of the module's declarations rest on a hole, and on which
/// ([`crate::incr::reuse::encode_resting`]). Last, the value of the `tactics` line.
pub(crate) type Says = [String; SAID];

/// How many strings [`Says`] has.
pub(crate) const SAID: usize = 10;

/// What a module's line says: what the head of its checked file gives, and `resting`, the ninth of [`Says`], which the caller has (empty: nothing rests on a hole). `head` is what
/// `bytes` were parsed to. `with_holes`: the line is for the record of the runs under `--allow-holes`. `walks`: the line lists modules that were walked, at places that may be tickets. `None`: the head is no text, or it states a hole and the line is for the plain
/// record: the module gets no line. `Some(None)`: a run has nothing to say of the module.
pub(crate) fn said_by(
    head: Head<'_>,
    bytes: &[u8],
    with_holes: bool,
    walks: bool,
    resting: String,
) -> Option<Option<Says>> {
    // A head mostly says nothing, and the parsed head shows that: the lines are read again, for their very words, only of one that says something.
    let listed = |list: &Option<crate::records::ReportJson>| {
        (list.as_ref()).is_some_and(|list| list.0.as_array().is_some_and(|list| !list.is_empty()))
    };
    let silent = head.notes().is_some_and(<[_]>::is_empty)
        && head.unused().is_empty()
        && head.warnings().is_empty()
        && (!walks || head.handles().is_empty())
        && !listed(&head.0.axioms)
        && head.rests_on().is_empty()
        && head.0.skipped.is_none()
        && head.tactic_calls().is_none();
    if silent && !listed(&head.0.holes) && resting.is_empty() {
        return Some(None);
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let mut said = [const { String::new() }; SAID];
    for line in text.lines() {
        let Some((key, val)) =
            (line.strip_prefix("--@ ")).map(|l| l.split_once(' ').unwrap_or((l, "")))
        else {
            continue;
        };
        match key {
            "notes" => said[0] = val.to_string(),
            "unused" => said[1] = val.to_string(),
            "warnings" => said[2] = val.to_string(),
            "handles" => said[3] = val.to_string(),
            "axioms" => said[4] = val.to_string(),
            "rests-on" => said[5] = val.to_string(),
            "skipped" => said[6] = val.to_string(),
            "holes" if val != "[]" && !with_holes => return None,
            "holes" if val != "[]" => said[7] = val.to_string(),
            "tactics" => said[9] = val.to_string(),
            _ => {}
        }
    }
    let none = |list: &str| list == "[]" || list.is_empty();
    let silent = said[0] == "[]"
        && said[1].trim().is_empty()
        && none(&said[2])
        && (!walks || said[3].is_empty())
        && none(&said[4])
        && none(&said[5])
        && none(&said[6])
        && none(&said[7])
        && said[9].is_empty()
        && resting.is_empty();
    said[8] = resting;
    Some((!silent).then_some(said))
}

/// The key under which an entry of the axioms line keeps the axiom's `depends_on_axioms`.
const RESTS_ON_KEY: &str = "rests_on";

/// The value of the axioms line for the reports `axioms`: each as a record's report is, and with the axioms that it rests on.
pub(crate) fn axioms_line(axioms: &[crate::session::DeclReport]) -> crate::records::ReportJson {
    let mut line = crate::incr::reuse::encode_reports(axioms, Default::default());
    let entries = line
        .0
        .as_array_mut()
        .expect("reports are encoded as a list");
    for (entry, axiom) in entries.iter_mut().zip(axioms) {
        entry[RESTS_ON_KEY] = json!(axiom.depends_on_axioms);
    }
    line.0.sort_all_objects();
    line
}

/// The rows of the declarations that `line` lists, the value of the `holes` line of a checked file's head, as [`Header::without_bodies`] reads it.
pub(crate) fn holes_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let listed = serde_json::from_str(line).map_err(|e| format!("bad holes line: {e}"))?;
    let stands = crate::incr::reuse::is_of_the_holes_line;
    on_the_line(
        &crate::records::ReportJson(listed),
        "holes",
        stands,
        src,
        tickets,
    )
}

/// The rows of the axioms that `line` lists, the value of the `axioms` line of a checked file's head, as [`Header::without_bodies`] reads it: their places held to `src`, the
/// module's source, and to its first `tickets` tickets.
pub(crate) fn axioms_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let listed = serde_json::from_str(line).map_err(|e| format!("bad axioms line: {e}"))?;
    let listed = crate::records::ReportJson(listed);
    let mut rows = on_the_line(
        &listed,
        "axioms",
        crate::incr::reuse::is_an_axiom,
        src,
        tickets,
    )?;
    // (by place, those at one place in the line's order, as [`Header::without_bodies`] has them: the two roads give one order)
    rows.sort_by_key(|d| d.span.start);
    Ok(rows)
}

/// The rows of the declarations that `line` lists, the value of the `skipped` line of a checked file's head, as [`Header::skipped_rows`] reads it; or what the record says in its place
/// of a module whose refusals are kept.
pub(crate) fn skipped_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    if let Some(kept) = crate::session::KeptRefusals::read(line) {
        return Ok(kept.rows);
    }
    let listed = serde_json::from_str(line).map_err(|e| format!("bad skipped line: {e}"))?;
    crate::incr::reuse::decode_skipped_over(&crate::records::ReportJson(listed), src, tickets)
        .map_err(|why| format!("the skipped line: {why}"))
}

/// The reports that the line `called` lists, each of which is to be one that belongs there.
fn on_the_line(
    line: &crate::records::ReportJson,
    called: &str,
    is_one: fn(&crate::session::DeclReport) -> bool,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let mut reports = crate::incr::reuse::decode_reports_over(line, src, tickets)
        .map_err(|why| format!("the {called} line: {why}"))?;
    if let Some(d) = reports.iter().find(|d| !is_one(d)) {
        return Err(format!(
            "the {called} line lists `{}`, whose report does not belong on that line",
            d.name
        ));
    }
    // (the decoder gives one report for each entry of the line, in its order)
    let entries = line.0.as_array().into_iter().flatten();
    for (d, entry) in reports.iter_mut().zip(entries) {
        if crate::incr::reuse::is_an_axiom(d) {
            let rests_on = serde_json::from_value(entry[RESTS_ON_KEY].clone());
            d.depends_on_axioms = rests_on.map_err(|_| {
                format!(
                    "the {called} line does not say which axioms `{}` rests on",
                    d.name
                )
            })?;
        }
    }
    Ok(reports)
}

// ============================================================================ writing

/// Kernel items as runs of ids: those that one module, or one group of declarations, has itself brought into a session. It is a list,
/// and not "every id from here up", because what a session holds need not come in module by module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Own {
    /// of definitions, of data declarations and of records: none empty, each run above the one before it
    runs: [Vec<std::ops::Range<u32>>; 3],
}

impl Own {
    /// Every id from `first` up (of definitions, of data declarations, of records) that `g` has issued.
    pub fn from_up(g: &Globals, first: [u32; 3]) -> Own {
        let issued = [g.defs().len(), g.datas().len(), g.records().len()];
        let mut own = Own::default();
        own.add(first, issued.map(|n| n as u32));
        own
    }

    /// `items`, which stand by kind and by rising id.
    pub(crate) fn of(items: impl IntoIterator<Item = ItemRef>) -> Own {
        let mut own = Own::default();
        for item in items {
            let (kind, id) = match item {
                ItemRef::Def(d) => (0, d.0),
                ItemRef::Data(x) => (1, x.0),
                ItemRef::Record(r) => (2, r.0),
            };
            match own.runs[kind].last_mut() {
                Some(run) if run.end == id => run.end += 1,
                _ => own.runs[kind].push(id..id + 1),
            }
        }
        own
    }

    /// And the ids from `from` up to `to`, without `to`. They lie above all that it has so far.
    pub fn add(&mut self, from: [u32; 3], to: [u32; 3]) {
        for (runs, (from, to)) in self.runs.iter_mut().zip(from.into_iter().zip(to)) {
            assert!(
                runs.last().is_none_or(|run| run.end <= from),
                "runs of ids are added from the lowest up"
            );
            if from < to {
                runs.push(from..to);
            }
        }
    }

    /// Whether `g` holds the same items under its ids and under `other`'s.
    pub fn same_items(&self, other: &Own, g: &Globals) -> bool {
        let defs = |own: &Own| own.defs(g).map(|(id, _)| id).collect::<Vec<_>>();
        let datas = |own: &Own| own.datas(g).map(|d| d.id).collect::<Vec<_>>();
        let records = |own: &Own| own.records(g).map(|r| r.id).collect::<Vec<_>>();
        defs(self) == defs(other) && datas(self) == datas(other) && records(self) == records(other)
    }

    /// Its definitions that `g` holds, by rising rank, and those of one rank by rising id. (An id that was spent on something refused or withdrawn holds nothing.)
    pub fn defs<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = (DefId, &'g antt_terms::globals::Def)> + 'g {
        let ids = self.runs[0].iter().cloned().flatten();
        let held = ids.filter_map(|id| Some((DefId(id), g.defs().get(id as usize)?)));
        let mut held: Vec<_> = held.collect();
        held.sort_by_key(|(_, d)| d.unfold_rank);
        held.into_iter()
    }

    /// Its data declarations that `g` holds, by rising id.
    pub fn datas<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = &'g antt_terms::data::DataDecl> + 'g {
        let ids = self.runs[1].iter().cloned().flatten();
        ids.filter_map(|id| g.datas().get(id as usize))
    }

    /// Its records that `g` holds, by rising id.
    pub fn records<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = &'g antt_terms::record::RecordDecl> + 'g {
        let ids = self.runs[2].iter().cloned().flatten();
        ids.filter_map(|id| g.records().get(id as usize))
    }

    /// Its kernel items that `g` holds: the definitions, then the data declarations, then the records.
    pub(crate) fn refs<'g>(&'g self, g: &'g Globals) -> impl Iterator<Item = ItemRef> + 'g {
        (self.defs(g).map(|(id, _)| ItemRef::Def(id)))
            .chain(self.datas(g).map(|d| ItemRef::Data(d.id)))
            .chain(self.records(g).map(|r| ItemRef::Record(r.id)))
    }
}

/// What the writer needs of one elaborated module: the slices of the session's tables it added.
pub struct ModuleSlice<'a> {
    /// the module's name
    pub name: &'a str,
    /// its library's name (empty in a session with no library)
    pub library: &'a str,
    pub source_hash: String,
    /// direct imports by name, each with its line ([`SeenLine`]) as this session has it; `None` for an import
    /// with no artifact this session — then no artifact is
    /// written (its line could not be honored by a reader)
    pub imports: Vec<(String, Option<SeenLine>)>,
    /// the other modules that its elaboration looked at ([`Header::saw`]), by name and in the order of the
    /// names, each with its line; `None` as for an import
    pub saw: Vec<(String, Option<SeenLine>)>,
    /// [`Header::stands`], each module by its name: one of `imports` or `saw`
    pub stands: Vec<Vec<String>>,
    /// [`Header::written`]
    pub written: Vec<(String, Option<Spelling>)>,
    /// [`Stated::passes`]
    pub passes: Vec<Row>,
    /// [`Header::reaches`]
    pub reaches: Vec<String>,
    /// [`Header::unowned`]
    pub unowned: bool,
    /// [`Stated::over_parts`]
    pub over_parts: bool,
    /// every read the module's groups made of OTHER modules' items, and a read of each row of another module that its scope check, or
    /// its plug-in, looked at (`crate::scope::Scoper::looked_at`), deduplicated ([`Stated::reads`]), or `None` when the session did not record them all
    pub reads: Option<Vec<OwnedRead>>,
    /// the source-derived fact a later run's import graph needs without parsing this module's
    /// source again ([`Stated::imports_written`])
    pub imports_written: &'a [String],
    /// [`Header::not_had`]
    pub not_had: &'a [String],
    /// [`Header::asked`]
    pub asked: &'a [AskedOutside],
    pub file: FileId,
    /// how many surface declarations it admitted ([`Stated::declarations`])
    pub declarations: usize,
    /// the limits that it was elaborated under ([`Stated::made_under`])
    pub made_under: Vec<MadeUnder>,
    /// the native extensions whose module its source names ([`Stated::natives`])
    pub natives: Vec<String>,
    /// [`Stated::walked`]
    pub walked: &'a [crate::scope::Walked],
    /// [`Header::paths`]
    pub paths: &'a [crate::scope::PathRead],
    /// [`Stated::unused`]
    pub unused: &'a [Span],
    /// [`Header::warnings`]
    pub warnings: &'a [crate::scope::HeaderWarning],
    /// [`Header::tactic_calls`]
    pub tactic_calls: Option<&'a [TacticCall]>,
    /// [`Stated::handles`]
    pub handles: &'a [crate::span::Handle],
    /// the reports of its declarations that stand in by their signatures ([`Stated::holes`])
    pub holes: crate::records::ReportJson,
    /// the reports of its declarations that are axioms ([`Stated::axioms`])
    pub axioms: crate::records::ReportJson,
    /// [`Stated::rests_on`]
    pub rests_on: &'a [crate::session::RestedOn],
    /// each of its kernel items that is an axiom or rests on one, by the kernel's name, with the hash of those axioms
    /// ([`crate::records::ReadKind::RestsOn`])
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    /// the reports of its declarations that were plainly skipped ([`Stated::skipped`]), a list
    pub skipped: crate::records::ReportJson,
    /// [`Stated::refused`]
    pub refused: Vec<String>,
    /// its declarations that have notes, with them ([`Header::notes`])
    pub notes: Vec<NotedDecl>,
    /// the module's source: what the notes' positions are positions in ([`Header::notes_fit`])
    pub src: &'a str,
    /// the rows the module entered in the elaborator's table, in the order it entered them:
    /// [`Table::entered_since`] of a mark taken before the module's first declaration
    pub rows: &'a [GlobalId],
    /// the kernel items the module added
    pub own: &'a Own,
    /// the numbers that its definitions get where the file is loaded ([`crate::session::numbered`])
    pub numbering: antt_text::binary::Numbering,
    /// of each top-level group of the module that brought more than one kernel item: its items (`crate::by_need`)
    pub groups: &'a [Vec<ItemRef>],
    /// the name of the module that brought a kernel item which is not this module's own; `None`: the build's own
    pub module_of: &'a dyn Fn(ItemRef) -> Option<String>,
    /// [`crate::by_need::Making::axioms_under`]
    pub axioms_under: &'a crate::hash::Map<ItemRef, Vec<antt_terms::syntax::DefId>>,
    pub exports: &'a ModuleExports,
    pub encode: ItemEncoder,
    /// node lists kept from encoding the module's records; from the session that holds its items only
    pub lists: &'a antt_text::binary::NodeLists,
}

/// Why a module gets no artifact (it stays source-only).
#[derive(Debug)]
pub enum NotWritten {
    /// an import of it, or another module that it looked at, was itself elaborated from source this session
    ImportFromSource(String),
    /// a declaration was rejected or left unadmitted (holes): the module's tables are not the
    /// whole module
    Unadmitted(String),
    /// the module's items admit no writable order (a cycle in their mention lists) or cannot be
    /// encoded (`antt_text::binary::NotEncodable`), or its written body was refused on a later LOAD
    /// before anything was admitted — the session then records the module source-only under this
    /// reason instead of re-writing the same bytes; also a caller's mistake the writer refuses
    /// (a group's declaration site before the group's origin, `crate::records`)
    RoundTrip(String),
    /// the encoded bytes did not read back as the module's checked items
    /// (`antt_text::binary::read_back`): a bug in antt's writer or reader, reported on every run
    NotReadBack(String),
    /// what some group of the module elaborated to depended on how much was left before a limit that no file states,
    /// with nothing refused (`crate::incr::Recorder::limit_felt`), or some group had no key because the
    /// key's walk ran out of stack, or a limit ended the look for an `open`'s fields: an artifact of it would not be what a run under a higher limit makes. The field names the limit, for
    /// whoever is told that the module has no file
    FeltTheLimit(crate::elab::error::Limit),
    /// a run of some group stopped on a bug of antt's, and what it read is lost; a later run may go through, and write the file
    ARunStopped(String),
}

/// What stands behind the name on a `written` line.
pub(crate) fn how_it_is_written(way: Option<&Spelling>) -> String {
    match way {
        None => "=".to_string(),
        Some(Spelling::OutOfReach(ways)) => (ways.iter()).fold("-".to_string(), |text, it| {
            format!("{text} {} {} {}", it.module, it.rest, it.gives)
        }),
        Some(through) => through.text("").into_owned(),
    }
}

/// A module's artifact as written: the file's bytes and the module's content hash ([`content_hash`]).
pub struct Written {
    pub bytes: Vec<u8>,
    pub content: String,
    /// from [`write`]: what the module shows ([`shows`]), as the file lists it. [`refreshed`] and [`restated`] leave the
    /// file's list as it was and give none
    pub shows: Vec<crate::records::Read>,
}

/// How a check encodes kernel items for its cache: antt-text's `encode` by default. A test hands
/// a check another, to show that the cache's writers refuse bytes that do not read back.
#[derive(Clone, Copy)]
pub struct ItemEncoder(pub EncodeItems);

/// The signature of antt-text's `encode_with`.
pub type EncodeItems = fn(
    &antt_text::binary::NodeLists,
    antt_text::binary::Source<'_>,
    &[ItemRef],
    &dyn Fn(DataId) -> Option<antt_terms::data::DataSig>,
) -> Result<Vec<u8>, antt_text::binary::NotEncodable>;

impl Default for ItemEncoder {
    fn default() -> ItemEncoder {
        ItemEncoder(antt_text::binary::encode_with)
    }
}

impl std::fmt::Debug for ItemEncoder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ItemEncoder")
    }
}

/// The head of a file that is never written ([`crate::session::CheckOptions::keeps_files`]): whoever writes parts reads its limits and extensions.
pub(crate) fn in_name_only<'a>(
    (name, library, source): (&str, &str, &str),
    mut lines: impl Iterator<Item = &'a (String, Option<SeenLine>)>,
    made_under: &[MadeUnder],
    natives: &[String],
) -> Result<Written, NotWritten> {
    let (kernel, content) = (kernel_id(), format!("in-name-only-{source}"));
    let mut out = format!(
        "--@ antt-checked {FORMAT}\n--@ kernel {kernel}\n--@ module {name}\n--@ library {library}\n--@ source {source}\n--@ content {content}\n"
    );
    if let Some((module, _)) = lines.find(|it| it.1.is_none()) {
        return Err(NotWritten::ImportFromSource(module.clone()));
    }
    made_under.iter().for_each(|it| out += &it.line());
    out += &format!("--@ natives {}\n--@ reads incomplete\n", natives.join(" "));
    out += "--@ exports - -\n--@ notes []\n--@ holes []\n--@ axioms []\n--@ rests-on []\n";
    Ok(Written {
        bytes: sealed(&out, &[]),
        content,
        shows: Vec::new(),
    })
}

/// The artifact for a module, or why none. The bytes returned have been read back: the file's
/// own framing and antt-text's reader give the items they were encoded from
/// (`antt_text::binary::read_back`), or this is `NotWritten::NotReadBack` and nothing is returned.
pub fn write(
    g: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    m: &ModuleSlice<'_>,
) -> Result<Written, NotWritten> {
    let showing = Showing {
        rows: m.rows,
        own: m.own,
        items_resting: m.items_resting,
        exports: m.exports,
    };
    let (shows, shows_blob, [whole_table, content]) = content_of(g, table, &showing);
    let outside = shallow_exports_hash(table, g, &m.exports.outside());
    let held = |lines: &[(String, Option<SeenLine>)]| {
        let held = |(module, held): &(String, Option<SeenLine>)| {
            (held.clone()).ok_or_else(|| NotWritten::ImportFromSource(module.clone()))
        };
        lines.iter().map(held).collect::<Result<Vec<_>, _>>()
    };
    let (imports, saw) = (held(&m.imports)?, held(&m.saw)?);
    let places: crate::hash::Map<&str, usize> = (m
        .imports
        .iter()
        .chain(&m.saw)
        .map(|(module, _)| module.as_str())
        .zip(0..))
    .collect();
    let place = |module: &String| {
        places.get(module.as_str()).copied().ok_or_else(|| {
            NotWritten::RoundTrip(format!(
                "module {module} stands in an order and has no line: a writer bug"
            ))
        })
    };
    let mut stands: Vec<Vec<usize>> = (m.stands.iter())
        .map(|row| row.iter().map(place).collect())
        .collect::<Result<_, _>>()?;
    // (in an order that is the file's own, whatever numbers the session has for its modules)
    stands.sort();
    stands.dedup();
    let paths: Vec<String> = (m.paths.iter())
        .map(|p| {
            let how = if p.rooted { "p" } else { "w" };
            format!("{} {} {} {how}", p.names, p.at.start, p.at.end)
        })
        .collect();
    let warnings: Vec<Value> = (m.warnings.iter())
        .map(|w| match w {
            crate::scope::HeaderWarning::Covered(c) => {
                let mut entry = vec![
                    json!(w.kind()),
                    json!([c.at.start, c.at.end]),
                    json!(c.spelling),
                    json!(c.module),
                    json!(c.names),
                ];
                if let Some(through) = &c.through {
                    entry.extend([json!(through), json!(c.rooted)]);
                }
                Value::Array(entry)
            }
        })
        .collect();
    let own = |key: &str| match key {
        "saw" => saw.iter().map(|it| it.line(key)).collect(),
        "stands" => (stands.iter())
            .map(|row| Vec::from_iter(row.iter().map(usize::to_string)).join(" "))
            .map(|row| format!("--@ stands {row}\n"))
            .collect(),
        "written" => (m.written.iter())
            .map(|(name, way)| format!("--@ written {name} {}\n", how_it_is_written(way.as_ref())))
            .collect(),
        "reaches" => format!("--@ reaches {}\n", m.reaches.join(" ")),
        "unowned" if m.unowned || m.reads.is_none() => "--@ unowned\n".into(),
        "not-had" if !m.not_had.is_empty() => format!("--@ not-had {}\n", m.not_had.join(" ")),
        "asked" => (m.asked.iter())
            .map(|it| format!("--@ asked {}\n", it.words()))
            .collect(),
        "paths" => format!("--@ paths {}\n", paths.join(" ")),
        "warnings" => format!("--@ warnings {}\n", json!(warnings)),
        "tactics" => (m.tactic_calls.iter())
            .map(|calls| format!("--@ tactics {}\n", TacticCall::line(calls)))
            .collect(),
        "notes" => notes_line(&m.notes),
        _ => String::new(),
    };
    let interface = interface(g, table, scope_globals, m)?;
    let interface_line = serde_json::to_string(&interface).expect("a value can be written");
    // the reads: one header line saying how many and how many bytes, the bytes themselves at the
    // END of the body region (after the items), so that the graph builder's header parse and a
    // reader's eye both pass over them in one line
    let reads_blob = m.reads.as_deref().map(encode_reads);
    let reads = match (&m.reads, &reads_blob) {
        (Some(reads), Some(blob)) => ReadsSection::Complete {
            count: reads.len(),
            bytes: blob.len(),
        },
        _ => ReadsSection::Incomplete,
    };
    // the body: the kernel items the module admitted (definitions — the elaborator's own
    // auxiliaries, projection functions and derived definitions among them —, data declarations,
    // records), each after what it mentions, in their binary form (antt-text's `binary`)
    let items = module_items(g, m.own, &|d| table.out_of_turn(d))?;
    // (a load numbers the definitions as they stand in the file)
    let mut below = None;
    for d in items.iter().filter_map(|it| match it {
        ItemRef::Def(d) => g.def(*d),
        _ => None,
    }) {
        assert!(
            below.replace(d.unfold_rank) < below && d.unfold_rank >= m.numbering.first,
            "where its module's checked file is loaded, `{}` would get another place in the unfolding order than it has here",
            d.name
        );
    }
    // every name the body carries for the module's OWN items is under the module's name: refused
    // here, where an honest session could break it
    let own_prefix = format!("{}.", m.name);
    if let Some(stray) = item_names(g, &items).find(|n| !n.starts_with(&own_prefix)) {
        return Err(NotWritten::RoundTrip(format!(
            "an item of the module is named `{stray}`, not under `{own_prefix}` — a writer bug"
        )));
    }
    let data_sig = |x| table.data_sig(x).cloned();
    let source = antt_text::binary::Source::of(g);
    let body = (m.encode.0)(m.lists, source, &items, &data_sig).map_err(|e| match e {
        antt_text::binary::NotEncodable::Term(why) => {
            NotWritten::RoundTrip(format!("cannot be encoded: {why}"))
        }
        antt_text::binary::NotEncodable::NoSignature(n) => NotWritten::RoundTrip(format!(
            "no retained signature for data declaration {n} — a writer bug"
        )),
    })?;
    // the directory behind them (`crate::by_need`). Where each item begins is where the reader stood when it read the item back
    let begins =
        antt_text::binary::read_back_with(m.lists, &body, source, &items, &data_sig, &own_prefix)
            .map_err(|e| NotWritten::NotReadBack(e.to_string()))?;
    let directory = crate::by_need::directory_of(&crate::by_need::Making {
        g,
        table,
        items: &items,
        begins: &begins,
        rows: m.rows,
        groups: m.groups,
        module_of: m.module_of,
        axioms_under: m.axioms_under,
    });
    let (directory_blob, items_bytes) = (directory.encode(), body.len());
    let some = |it: &&crate::records::ReportJson| it.0.as_array().is_some_and(|it| !it.is_empty());
    let stated = Stated {
        kernel: kernel_id(),
        module: m.name.to_string(),
        library: m.library.to_string(),
        source: m.source_hash.to_string(),
        content: content.clone(),
        tables: [outside, whole_table],
        shows: shows_blob.len(),
        imports,
        passes: m.passes.clone(),
        over_parts: m.over_parts,
        imports_written: Some(m.imports_written.to_vec()),
        declarations: m.declarations,
        made_under: m.made_under.clone(),
        natives: Some(m.natives.to_vec()),
        walked: m.walked.to_vec(),
        unused: m.unused.to_vec(),
        handles: m.handles.to_vec(),
        holes: Some(m.holes.clone()),
        axioms: Some(m.axioms.clone()),
        rests_on: Some(m.rests_on.to_vec()),
        skipped: Some(&m.skipped).filter(some).cloned(),
        refused: m.refused.to_vec(),
        reads,
        items: items.len(),
        directory: directory_blob.len(),
        interface_line: Some(interface_line.as_bytes().into()),
        ..Stated::default()
    };
    let mut body = body;
    body.extend_from_slice(&directory_blob);
    body.extend_from_slice(&shows_blob);
    if let Some(blob) = reads_blob {
        body.extend_from_slice(&blob);
    }
    let bytes = sealed(&stated.lines(&own), &body);
    // A load installs what these bytes decode to unchecked, so they
    // are read the way a load reads them (header framing, then antt-text's reader) before any
    // caller can write them.
    let header = Header::parse(&bytes)
        .map_err(|e| NotWritten::NotReadBack(format!("its header does not parse: {e}")))?;
    if header.notes.as_deref() != Some(&m.notes[..]) {
        return Err(NotWritten::NotReadBack(
            "its notes line does not read back as the module's notes".into(),
        ));
    }
    if (&header.written, &header.passes, &header.asked[..]) != (&m.written, &m.passes, m.asked) {
        return Err(NotWritten::NotReadBack(
            "its written, passes, applies, covers or asked lines do not read back".into(),
        ));
    }
    // (a later run sets aside a file whose notes do not fit its source, and says so only under
    // ANTT_CACHE_DEBUG: the module would quietly never be warm)
    header.notes_fit(m.src).map_err(NotWritten::NotReadBack)?;
    // (the interface line is cut out as it was put in, so what it was written from stands for what it parses to)
    if header.interface_line.as_deref().map(<[u8]>::trim_ascii_end)
        != Some(interface_line.as_bytes())
    {
        let why = "its interface line is not cut out of the file as it was put in";
        return Err(NotWritten::NotReadBack(why.into()));
    }
    let _ = header.interface.set(Some(interface));
    header.sites_fit(m.src).map_err(NotWritten::NotReadBack)?;
    // (IN PART: what was not admitted is stated, and what is stated as skipped reads back)
    (header.states_what_its_rows_lack()).map_err(NotWritten::NotReadBack)?;
    header
        .skipped_rows(m.src)
        .map_err(NotWritten::NotReadBack)?;
    // (the items were read back above, before the header stood around them: what a load will cut out of the file is those bytes)
    if header.kernel_items(&bytes) != &body[..items_bytes]
        || crate::by_need::Directory::decode(header.directory_bytes(&bytes)).as_ref()
            != Ok(&directory)
    {
        return Err(NotWritten::NotReadBack(
            "its items or its directory are not cut out of the file as they were put in".into(),
        ));
    }
    // (AXIOMS: the bytes give back the items as the kernel holds them. So if those that it holds with no body are the declarations of the
    // two lines, the lines are true of the bytes. A run that leaves the file unopened has nothing else to go by.)
    let stated = header
        .without_bodies(m.src)
        .map_err(NotWritten::NotReadBack)?;
    let mut stated: Vec<String> = (stated.iter())
        .map(|d| format!("{own_prefix}{}", d.name))
        .collect();
    let mut held: Vec<String> = (items.iter())
        .filter_map(|it| match it {
            ItemRef::Def(d) => g.def(*d).filter(|d| d.body.is_assumed()),
            _ => None,
        })
        .map(|d| d.name.to_string())
        .collect();
    stated.sort();
    held.sort();
    if stated != held {
        return Err(NotWritten::NotReadBack(format!(
            "its lines state {} declaration(s) with holes or axioms, and its body holds {} definition(s) with no body, or others: {stated:?} against {held:?}",
            stated.len(),
            held.len()
        )));
    }
    if header.parsed_shows(&bytes).as_ref() != Ok(&shows) {
        return Err(NotWritten::NotReadBack(
            "its list of what the module shows does not read back".into(),
        ));
    }
    Ok(Written {
        bytes,
        content,
        shows,
    })
}

/// An artifact found valid where its module reaches other libraries than its file says: the `--@ reaches` line brought up
/// to date (`reaches`), the `head` and `digest` lines recomputed, all else as it was. Apart from the limits lines, this is
/// what checking the module again would write, and the next run can judge it apart from the session
/// ([`Header::asks_more`]). `None` if the bytes do not parse as this format's header.
pub fn refreshed(bytes: &[u8], reaches: &[String]) -> Option<Written> {
    let mut out = String::new();
    let mut pos = 0;
    let mut at_body = false;
    let mut own = None;
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        let end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |i| pos + i + 1);
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        pos = end;
        if line.starts_with("--@ reaches ") || line == "--@ reaches\n" {
            out += &format!("--@ reaches {}\n", reaches.join(" "));
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
            // (re-made below)
        } else if line.starts_with("--@ body ") {
            at_body = true;
            break;
        } else {
            if let Some(content) = line.strip_prefix("--@ content ") {
                own = Some(content.trim_end().to_string());
            }
            out += line;
        }
    }
    if !at_body {
        return None;
    }
    Some(Written {
        bytes: sealed(&out, &bytes[pos..]),
        content: own?,
        shows: Vec::new(),
    })
}

/// An artifact with its `--@ limits` lines replaced by those of `pairs` and its digest line recomputed; the
/// body and every other line as they were. `None` if the bytes do not parse as this format's
/// header.
pub fn restated(bytes: &[u8], pairs: &[MadeUnder]) -> Option<Written> {
    let mut out = String::new();
    let mut pos = 0;
    let mut at_body = false;
    let mut own = None;
    let mut stated = false;
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        let end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |i| pos + i + 1);
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        pos = end;
        if line.starts_with("--@ limits ") {
            // (all of them where the first stood)
            if !std::mem::replace(&mut stated, true) {
                for made in pairs {
                    out += &made.line();
                }
            }
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
            // (re-made below)
        } else if line.starts_with("--@ body ") {
            at_body = true;
            break;
        } else {
            if let Some(content) = line.strip_prefix("--@ content ") {
                own = Some(content.trim_end().to_string());
            }
            out += line;
        }
    }
    if !at_body {
        return None;
    }
    Some(Written {
        bytes: sealed(&out, &bytes[pos..]),
        content: own?,
        shows: Vec::new(),
    })
}

/// Every kernel name `items` carry as their OWN: a definition's, a data declaration's sorts' and
/// constructors', a record's.
fn item_names<'g>(g: &'g Globals, items: &'g [ItemRef]) -> impl Iterator<Item = &'g str> + 'g {
    items
        .iter()
        .flat_map(move |it| -> Box<dyn Iterator<Item = &'g str> + 'g> {
            match *it {
                ItemRef::Def(d) => Box::new(g.def(d).map(|x| &*x.name).into_iter()),
                ItemRef::Data(x) => Box::new(g.data(x).into_iter().flat_map(|d| {
                    d.sorts
                        .iter()
                        .map(|s| &*s.name)
                        .chain(d.cons.iter().map(|c| &*c.name))
                })),
                ItemRef::Record(r) => Box::new(g.record(r).map(|x| &*x.name).into_iter()),
            }
        })
}

/// The kernel items a module added, `own`, in an order a reader can admit them one by one: each after every item of the module
/// it mentions (the kernel's own `mentions` lists; among the ready ones, lowest arena position
/// first, which is admission order whenever that was already a dependency order).
pub(crate) fn module_items(
    g: &Globals,
    own: &Own,
    out_of_turn: &antt_text::session::OutOfTurn<'_>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)> = Vec::new();
    for (id, d) in own.defs(g) {
        nodes.push((
            ItemRef::Def(id),
            out_of_turn(id).map_or((d.block.start, d.block.end), |at| (at, at)),
            d.mentions.clone(),
        ));
    }
    for d in own.datas(g) {
        nodes.push((
            ItemRef::Data(d.id),
            (d.block.start, d.block.end),
            d.mentions.clone(),
        ));
    }
    for r in own.records(g) {
        nodes.push((
            ItemRef::Record(r.id),
            (r.block.start, r.block.end),
            r.mentions.clone(),
        ));
    }
    ordered(nodes)
}

/// The name by which the kernel knows an item: a data declaration's is its first sort's ([`data_key`]).
pub(crate) fn item_name(g: &Globals, it: ItemRef) -> &str {
    name_among(Installed::of(g), it)
}

/// [`item_name`], on any thread.
pub(crate) fn name_among(g: Installed<'_>, it: ItemRef) -> &str {
    match it {
        ItemRef::Def(d) => &g.def(d).expect("admitted").name,
        ItemRef::Data(x) => &g.data(x).expect("admitted").sorts[0].name,
        ItemRef::Record(r) => &g.record(r).expect("admitted").name,
    }
}

/// These items, whichever they are, each after every one of them that it mentions, in passes over their names. So the order is a
/// function of the set, whatever order a session admitted them in.
pub(crate) fn in_order(
    g: Installed<'_>,
    mut items: Vec<ItemRef>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let mentions = |it: ItemRef| match it {
        ItemRef::Def(d) => g.def(d).map(|x| x.mentions.clone()),
        ItemRef::Data(x) => g.data(x).map(|x| x.mentions.clone()),
        ItemRef::Record(r) => g.record(r).map(|x| x.mentions.clone()),
    };
    items.sort_by_key(|it| name_among(g, *it));
    ordered(
        (items.into_iter().zip(0..))
            .map(|(it, place)| (it, (place, 0), mentions(it).unwrap_or_default()))
            .collect(),
    )
}

/// The items of `nodes`, each given with its place in the arena and what it mentions, in the order of [`module_items`].
fn ordered(
    mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let among: Set<ItemRef> = nodes.iter().map(|n| n.0).collect();
    let own = |it: &ItemRef| among.contains(it);
    nodes.sort_by_key(|n| n.1);
    let mut out: Vec<ItemRef> = Vec::with_capacity(nodes.len());
    let mut placed: Set<ItemRef> = Set::new();
    while out.len() < nodes.len() {
        let before = out.len();
        for (it, _, mentions) in &nodes {
            if placed.contains(it) {
                continue;
            }
            if mentions
                .iter()
                .all(|m| !own(m) || placed.contains(m) || m == it)
            {
                out.push(*it);
                placed.insert(*it);
            }
        }
        if out.len() == before {
            return Err(NotWritten::RoundTrip(
                "the module's items admit no dependency order (a cycle in their mentions)".into(),
            ));
        }
    }
    Ok(out)
}

/// The entry of `holds` ([`Header::json`]) for a row. `None`: it is a constructor's or a field's.
fn declared_json(row: &Value) -> Option<Value> {
    use crate::report::DeclKind;
    let kind = match row["kind"].as_str()? {
        "sort" => DeclKind::Data,
        "record" => DeclKind::Record,
        "lifted" => DeclKind::Lifted,
        "set" => DeclKind::Set,
        _ => DeclKind::Definition,
    };
    Some(json!({"name": row["name"], "kind": kind.name(), "pub": row["private"] == false}))
}

/// The entries of `names` ([`Header::json`]): the rows of the table of `module`, but for constructors.
fn names_json(interface: &Value, module: &str) -> Vec<Value> {
    let list = |key: &str| interface[key].as_array().into_iter().flatten();
    let dotted = |it: &Value| it.as_str().map(|it| it.replace(' ', "."));
    let item = |row: &Value, name: &str| json!({"spelling": dotted(&row["spelling"]), "name": name, "pub": row["pub"], "module": false});
    let own = list("exports").filter_map(|row| {
        let declared = &interface["globals"][row["global"].as_u64()? as usize];
        let name = format!("{module}.{}", declared["name"].as_str()?);
        declared["kind"]
            .get("con")
            .is_none()
            .then(|| item(row, &name))
    });
    // (a constructor's stable name is two words)
    let brought = list("uses").filter_map(|row| {
        let name = row["of"].as_str().filter(|it| !it.contains(' '))?;
        Some(item(row, name))
    });
    let modules = list("modules")
        .map(|row| json!({"spelling": dotted(&row[0]), "name": dotted(&row[1]), "pub": row[2], "module": true}));
    own.chain(brought).chain(modules).collect()
}

fn fixity_row(f: &crate::ast::Fixity) -> rows::Fixity {
    let assoc = match f.assoc {
        crate::cst::Assoc::Non => rows::Assoc::Non,
        crate::cst::Assoc::Left => rows::Assoc::Left,
        crate::cst::Assoc::Right => rows::Assoc::Right,
    };
    let level = f.level;
    rows::Fixity { assoc, level }
}

fn fixity_of(f: rows::Fixity) -> crate::ast::Fixity {
    let assoc = match f.assoc {
        rows::Assoc::Non => crate::cst::Assoc::Non,
        rows::Assoc::Left => crate::cst::Assoc::Left,
        rows::Assoc::Right => crate::cst::Assoc::Right,
    };
    let level = f.level;
    crate::ast::Fixity { assoc, level }
}

pub(crate) fn fixity_json(f: &crate::ast::Fixity) -> Value {
    fixity_row(f).json()
}

pub(crate) fn fixity_of_json(v: &Value) -> Result<Option<crate::ast::Fixity>, String> {
    Ok(rows::Fixity::of_json(v)?.map(fixity_of))
}

fn binder_row(b: &ImplicitBinder) -> rows::Binder {
    let (name, instance) = (b.name.clone(), b.instance);
    rows::Binder { name, instance }
}

fn binder_of(rows::Binder { name, instance }: rows::Binder) -> ImplicitBinder {
    ImplicitBinder { name, instance }
}

pub(crate) fn binder_json(b: &ImplicitBinder) -> Value {
    binder_row(b).json()
}

pub(crate) fn binder_from_json(v: &Value) -> Option<ImplicitBinder> {
    rows::Binder::of_json(v).map(binder_of)
}

fn kind_row(k: &GlobalKind, local: &impl Fn(GlobalId) -> usize) -> rows::Kind {
    match *k {
        GlobalKind::Def => rows::Kind::Def,
        GlobalKind::Sort => rows::Kind::Sort,
        GlobalKind::Con { sort } => rows::Kind::Con { sort: local(sort) },
        GlobalKind::Record => rows::Kind::Record,
        GlobalKind::Field {
            record,
            index,
            fixity,
            public,
            opened,
        } => rows::Kind::Field {
            record: local(record),
            index,
            fixity: fixity.as_ref().map(fixity_row),
            public,
            opened,
        },
        GlobalKind::Lifted => rows::Kind::Lifted,
        GlobalKind::Set => rows::Kind::Set,
