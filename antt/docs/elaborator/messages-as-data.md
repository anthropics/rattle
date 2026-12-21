# Messages as data: the types, and how a place is converted

*For whoever converts one of AnTT's messages, or reads one from Rust. The code: `crates/antt-elab/src/matter.rs`, `matter/`, and `Typed` in `message.rs`. Every finding, with its code, what it means and its fields, and every type of field with its forms: `codes/`. Paths below are under `crates/antt-elab/src`.*

**In short.** What AnTT KNEW when it made a message stays a value that a caller can match on. A whole name is one unit and may be a string; a sentence is not. To convert a place: draw a variant from what was in hand, say its words in `word`, make the error by `ElabError::of_checked` with the old expression beside it, and test the variant's fields (section 6).

## 1. The model

The core of the elaborator and the tactics make no message: what they find is data (`antt-tree`'s `Finding`: a kind, a place, and parts with handles for terms), from which the session draws the findings of this page when the group has ended.

A message is a root and a list of what was done to it since.

| call | gives |
|---|---|
| `Message::of(finding)`, `ElabError::of(span, finding)`, `ScopeError::of(span, finding)`, `SyntaxError::of(span, finding)` | the message or error of a finding; the English is made here and now |
| `Message::matter()` | `Option<&Matter>`; `None`: made by code that is not converted yet, or held inside another message with its words alone (below) |
| `Message::added()` | what was done since, as data, in order (`matter::Added`; all of them: `codes/types-matter.md`). Among them: the clause on where the two sides differ as printed, or printed further than they are quoted; the clause on what they compute to, with what each side computes to (or the side as quoted, if it was not computed), or the one pair in which the normal forms differ, as terms; that a trial run bore a hint out, with what it unfolded; that the hints on unfolding were taken out of the words, and why; the aside on a case of a bare `elim`; the remark on what a set stands for in a list of a tactic's call; a note in brackets after a syntax error; a likely cause after what the operator parser found; the advice on a module's whole path behind "… is not in scope", of a dotted name after `unfolding` or `unfold … in`. AN ENTRY CAN TAKE SOMETHING BACK: whoever reads a matter reads `added()` with it |
| `Message::since()` | `Whole`; `SaysMore`: words were added that are not data; `SaysOther`: something that the matter holds was taken back or is said otherwise, and no entry of `added()` says so |
| `Message::changed_by()` | by which calls, where that is not data (`Door`) |
| `ElabError::reclassed()` | the error's kind is no longer its matter's |

- **The invariant.** Where `since()` is `Whole`, the message equals what `word` makes of the matter with each of `added` applied in order.
- **A call that changes a finished message says so** (`touch(Door::…)` in `message.rs`), and only where it has changed something. A change that is data goes through `Message::adding`.
- The matter counts for nothing in `==`, and `{:?}` prints `typed: _`: two messages are equal if they say the same, whichever code made them.
- **A change of meaning is no addition.** A place that tells a refusal anew, under another kind, makes a finding of that kind which holds the old message as a value (`ElabError::told_anew`, `HeldMessage`; section 6).
- **What holds another message has private fields and one maker, which flattens what is inside**, so that the nesting is bounded by a constant that the code makes: `message::Bottom`, `matter::HeldMessage`. The message that a `Bottom` holds has no matter, since a matter can hold parts. The message that a `HeldMessage` holds has its matter unless that matter holds a message in its turn.

## 2. A variant's home is what went wrong

`Matter` has one arm for each kind of `ElabErrorKind`, and `matter/<kind>.rs` holds that kind's `enum Finding` with all its words. `homes!` makes `Matter` from one list, and the compiler holds that every kind has a home. A kind of which nothing is converted yet has an empty `Finding`, by a line under `stubs!` in `matter.rs`. Whoever converts its first place takes that line out, writes the file and adds its `pub mod` line: the public path stays.

- **What a caller is promised of a variant: its code, its fields' names, their types.** The code is a string written out at the variant, lower case with hyphens, unique over all homes (a test), renamed only to correct its spelling. It loses no apostrophe: `field-of-a-record-…`, not `records-field-…`, which reads as a plural. One variant for each code.
- The source file stays the unit of work and of review. A hand appends to several homes.
- **One arm is no kind's: `Matter::ByATactic`**. What a tactic finds is declared by a form of `shaped!` of its own, since a tactic may be a plug-in's: a plug-in's in its own crate, AnTT's own under `elab/forms/`. Each such variant states its kind and a class after its code. `At::found` alone makes an error of one, in one of its forms: `At::told_anew` for a finding that holds a refusal of the elaborator's, `At::found_with` for one that holds the clause on a shown value's unknowns, `At::found_about` for one about an unknown, `KernelSaid::found` for one that quotes the kernel. What AnTT itself finds of any tactic's call goes by the same arm (`matter/any_tactic.rs`, the home of no kind). The head of `tactic.rs` has the author's side and the host's.

## 3. What a field may be

| a field is | type | made by |
|---|---|---|
| a term, a type, a face, a dimension | `ShownTerm` | `ShownTerm::of` a part that one of `Elab`'s printers made; `try_of` a part from elsewhere; a tactic's: from the fields of its refusal (`matter::Makes`). To show less of one, `clipped` the datum, never the part. Two that are held against each other and may read alike: `ShownTerm::tell_apart`, which swaps both for fuller prints or neither, so it comes before any copy is taken |
| a name | `NamedItem`: `whole()`; `module()`, the module that declares the item, so that nobody cuts `whole` at a dot (`lib.M` for the projection function `lib.M.R.f`); `spelled()`; `is_out_of_reach()`; `is_instance()`, of an argument that is written in `⦃ ⦄` | `Elab::named_in`, `named_as_written`, `named_bare`, `named_at` a token, `named_label`, `named_implicit`, `named_as_said`, `named_so`; `Scoper::item`, `named_by`, `word`, and `scope::operator_named` for the operator parser; the session's `found::asked_for`, `Elaborating::declared_as`, `found::as_it_calls_itself` (a plug-in or a native extension: no item of the language, spelled only); a tactic's: from its fields; and `NamedItem::as_code_spells_it` for a name that the tactic's own code spells out |
| a part of an operator's name: the `+` of `◌+◌` | `NamePart`: `text()`. It names nothing by itself, and is stated as the operator's name holds it. A string in the report | `scope::name_part`; `NamePart::of` is called in `scope/found.rs` alone (the test holds only that it is one of the four files below) |
| a module | `NamedModule`, a `NamedItem` by another name: `whole()` is the session's name for it | `Scoper::module_had`, `module_spelled`; the session's `found::module` |
| the author's own text | `Quoted`; `text()` is `None` for what a host built | `Elab::quoted` a node; `quoted_as_kept` text that was kept; the reader's (the lexer's, the layout pass's, the parser's) `parse::quoted` a token's text, a name or a character, and `Parser::token`, which gives a token as a sentence names it (`parse/found.rs`); a tactic's: from its fields |
| a reserved word or sign | `token::Rw` itself, so that a Rust caller matches on the word; the report writes its spelling | the token's kind |
| a syntax that the file's header imports | `ImportedSyntax`: `word()`, `open()`, `close()`, `export()`, `module()`; in the report an object with those keys. Which piece a sentence is about is for the finding to say | `ImportedSyntax::of(&SyntaxImport)`: of the thing; called in `token/found.rs` alone (a test) |
| the token at which a stretch of AnTT text inside a plug-in's syntax is to end, which the plug-in's own code names | `EndingToken`: `text()`; in the report a string | `EndingToken::of`, called in `token/found.rs` alone (the same test) |
| a sentence that a tactic gave in words alone | `WordsOfATactic`: `text()` | a field of a tactic's refusal (`matter::Part::Word`) |
| a piece of a tactic's syntax, as the tactic's declaration in Rust gives it: neither the author's text nor an item's name | `DeclaredSyntax`: `text()` | `DeclaredSyntax::of_a_shape`, `of_an_option`: of the thing, and of no string; called in `elab/shows/tactic.rs` alone (a test) |
| a file's path | `FilePath`: `text()`, the path as the sentence displays it. It is as THE RUN saw it, relative or absolute as it was given: not to be compared across machines or folders. A string in the report | the session's `found::file`: of the path, and of no string; `FilePath::of` is called in `session/words/found.rs` alone (a test) |
| a number, a flag, a limit, a place that is not printed | `u64`, `u32`, `usize`, and `i128` for one that may be negative or wider than 64 bits (`Data::Signed`); `bool`; `Limit`; `Span` | |
| the kind of a refusal of the kernel's | `antt_terms::ErrorKind` | |
| a place that is printed; an advised import; why a module cannot be had; a module that bars a path, and why | `message::Place`, `Import`, `ImportRefused`, `NotHad` | |
| a limit that a task met, with the kernel's figures | `elab::error::LimitMet` | `Wording::limit_met` says the limit's own sentence, which is made of the figures alone (`antt_text::words::in_words`). A task that ends early gives one (`LimitMet::of`); a refusal of an admitting call says first where it stood, and is still the kernel's sentence in words. |
| a level | `ShownLevel` (it flattens an expression: not settled) | |
| a metavariable's name, as the message's terms show it | `MetaName`: `?3`, `?ℓ0`; a named hole by its number too; it means something within one message | |
| several; perhaps none; something large | `Vec<T>`, `Option<T>`, `Box<T>` | |
| a clause of the sentence | a sub-enum, a struct or a newtype by `shaped!`; in `matter/clauses.rs` if findings of several kinds hold it | |
| a metavariable that is not determined yet; with what decides it | `clauses::Open`; `clauses::Undetermined` | `Elab::open`, `open_by_its_own_origin`; `Elab::finds_undetermined`; a tactic's: from its fields |
| that functions from `𝕀` are all that makes a type a pretype | `Option<clauses::OnlyLines>` | `elab::only_lines` |
| another message, whole: a refusal that is told anew | `HeldMessage`: `kind()`, the kind that the error was of; `message()`, with that message's own `matter()`, `added()`, `since()`. Two levels and no more: a message whose matter holds a message is held with its words alone | `ElabError::told_anew`, which gives the error's message to the new finding; for a tactic's finding, `At::told_anew`; `ElabError::held`, for a refusal that ANOTHER error's finding quotes; `names.rs`, for a refusal of a name that holds another (`names::held`) or the lexer's |
| a clause that is not converted yet | `NotYet` (section 4) | |

Each field's type must be a `Datum`. `matter.rs` and the macro alone say what is one; a test reads every file under `matter/` and refuses `Datum for`, `String`, `format!` and the handles' names. A term's maker takes the part, and a quoted text's takes the term. (`names.rs` quotes, by the reader's maker, a string that a front end handed over as a name.) `Elab`'s makers of a name still take its text; the scope checker's take a row of a table, a table, a word of a line; the session's take what a refusal asked for, a name that the module declares, a name that the kernel has, a row of the table, the text of a constructor's or a level's name, a module's name, a library's name, what a plug-in or a native extension calls itself, a clause, a slot or a reason of the generator's. The makers stand in four files, `elab/mod.rs`, `parse/found.rs`, `scope/found.rs` and `session/words/found.rs` (a test). One maker is of no thing: `NamedItem::as_code_spells_it` takes a literal of the code's.

`shaped!` declares a type from one list, in six forms: a kind's findings (`pub enum Finding in Kind { /// doc  Variant = "its-code" { field: Type } }`); the findings of `KernelRejected`, each of which names the kernel's kind after its code (`Variant = "its-code" of KernelsKind { … }`, or `of ItsOwn` for one that holds the kernel's refusal); what a tactic's code finds, in whatever crate (`pub enum Name of a tactic { /// doc  Variant = "its-code" in Kind, Class { … } }`); a clause's forms; a struct; a newtype. It is public, for the third form's sake. A doc comment is required on the type and on each variant, and no field is called `code`, `form`, `since`, `added` or `cut`, which the report's JSON has for itself: the compiler holds both.

## 4. `NotYet` has a bottom

A sentence is a tree of clauses made over several functions, and is converted from the root down: `NotYet::of(Outstanding::SentenceOfTheKernel, parts)`.

- The tag comes from a closed list, each with the work that will convert it.
- `parts()` is public: a caller gets the clause with its edges today.
