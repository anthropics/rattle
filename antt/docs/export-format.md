# The stored items of a session, as bytes: the export format

What `crates/antt-export` writes, for checkers outside AnTT. No proof says that what AnTT accepts is derivable in the written theory (`docs/kernel/`). It can be tested item by item: a program outside AnTT annotates an admitted item as the theory's formers are annotated, and a small proved checker judges the result. For that one needs the item as the kernel holds it, and something to hold the written bytes to.

**The idea.** AnTT has a content hash of every item. (Its cache goes by other hashes, which cover the names of bound variables too. Those are not exported.) A definition has two, of its interface and of its body. A data or record declaration has one. They are made outside the kernel, from the kernel's public API (`crates/antt-text/src/digest.rs`: `Hashed::iface_hash`, `body_hash`, `data_hash`, `record_hash`). Each digest is the SHA-256 of a MESSAGE, a tagged, self-delimiting encoding of the item's terms. The file holds each digest, as `antt_text::digest` gives it, and the message, written a second time by this crate over the kernel's public API. A reader hashes the message as it stands, compares, and then decodes it.

**What is believed and what is checked.**
- CHECKED by a digest: every message. `src/stream.rs` and `src/message.rs` write them, and a slip there shows as a digest that does not match. Through its message a reader also checks an item's KIND (the message's first string) and a record's and a data declaration's NAME (it is in the message). Of admissions it checks this much: an item said to be 2 is a definition whose body's message is "antt def assumed", and a definition said to be 1 has a body, or is a sealed constant or a proposition symbol (its body's message is "antt def sealed" or "antt def symbol"). It cannot see a 2 written as 3.
- BELIEVED, since nothing in a file can check it: that the digests were made of this session's items, as its kernel holds them (the kernel itself hashes nothing, so no digest is its word); that the list holds every item of the session, nothing more, in the kernel's order (a reader sees only that an item stands after what it names); EVERY ITEM'S ADMISSION, beyond the little said above (no digest of a declaration covers its admission); and, of a definition, WHICH INTERFACE DIGEST, WHICH BODY DIGEST AND WHICH NAME BELONG TOGETHER. The two messages of a definition have no field in common, and neither holds its name. So a file in which two definitions' bodies are exchanged, or their names, from which an item that nothing depends on is left out, or to which a copy of a definition is added under a new name, is made of genuine digests, and a reader cannot in general tell it from a true one. (It can where the level arity, an admission, the order or the mentions give the exchange away; and the mentions can be rewritten.) Nor is anything in a file a secret of the kernel's: whoever writes one can give an assumed definition a body, that body's true digest and admission 1. Also believed: the header's byte for the trust report and its two strings.
- UNDER NO DIGEST: section 5's fields. A reader can hold much of them to the messages, and an item's mentions to the names in its streams; `tests/common/reader.rs` does, and lists at its head what it holds. Such cross-checks catch a slip of the writer's. They do not make a file trustworthy: the mentions can be rewritten to fit. Of a definition's name a reader sees only that each name a stream uses is that of some earlier item of the right kind and level arity, and that the mentions agree. That catches a slip that gives one definition another's name only if some dependent mentions one of the two and not the other, and it catches no slip in the name of a definition that nothing names.

Who is believed: `src/lister.rs`, which copies the list, the names, the admissions and the byte from the kernel's public API, asks `antt_text::digest` for the digests, and is kept small enough to read; `antt_text::digest` and this crate's second writing, for reading the kernel's arena truly (a slip in one encoding shows against the other, but both read through the same public API); `src/beside.rs`, for the names in section 5 that nothing holds; the loop of `src/file.rs` that puts an item's kind, name and admission before that item's digests and messages; and the command that made the session. `tests/asks_the_kernel.rs` holds the lister and that loop to the kernel in what they pair, count and order: it reads each exported file back and asks the kernel about each item by its name, where the lister goes through the kernel's lists by position. `tests/command.rs` starts the command.

What a digest identifies: an item's terms as trees, not the item. Two definitions with equal level arity, type and body have equal digests, however their terms share. A name inside a message is only a name: no digest covers what the item named IS, so replacing an item whole leaves its dependents' digests valid.

What would leave less to believe: a digest over a definition's name and its two digests, and one over the session's list in order. There is none today. To be the kernel's own word, they would have to be made in the kernel crate, which hashes nothing.

Sections 1 to 3 DESCRIBE what `antt_text::digest` does. They change only if its encoding does, which moves every digest; its comment on its tags is "never renumber, only append". `tests/digests.rs` holds the second writing to its digests over every item of every accept fixture, and to the public `digest::hash_term` over the subterms of some. `tests/other_sessions.rs` does the same for an assumed definition, and for what no core fixture has: items on trust, a native literal. `tests/common/reader.rs` is a reader written from this page; `tests/reads_back.rs` has it take every byte of those files to pieces.

## 1. Primitives
| name | bytes |
|---|---|
| u8 | one byte |
| u32, u64 | little-endian, fixed width |
| str | u64 length in bytes, then the bytes (UTF-8) |
| bytes | u64 length, then the bytes |
| level | u64 constant n; u32 count k; then k times (u32 parameter, u64 offset), STRICTLY increasing in the parameter: the normal form max(n, α₁ + n₁, …), which is canonical and SATURATED: n ≥ every nᵢ, so α + 1 is written with constant 1. A parameter is its position among the enclosing item's level parameters; in a data declaration's elim_ty, and in no other root, the parameter numbered exactly the level arity also occurs: it is κ, the motives' level |
| levels | u32 count, then that many level |

## 2. The stream of one term (one ROOT)
Pre-order. Each node the first time it is reached: one RECORD (a tag byte, its own data), then the streams of its children in the order given. A tree met again: tag 0 and the u32 ORDINAL of its first occurrence. Ordinals count first occurrences from 0, in the order written; a back-reference takes no ordinal. Two nodes are the same tree if their records are equal and their children are the same trees, so the stream does not show how the kernel's arena shares. The table of trees met is fresh for every root. After the root's stream, inside a digest, comes the END byte 255.
BACK-REFERENCES. Any node can be one, a leaf too. EVERY tree that was written before under the root is one, so a tree has one stream, and a reader can re-encode a tree to its digest. A back-reference may stand under a different number of binders than the first occurrence; its indices are read as they stand, unshifted. It never names an ancestor, so the node it names is complete.
DECODING is by recursive descent only: nothing marks where a child's stream ends but its own structure (a whole record tree, or the 5 bytes of a back-reference). A byte that the tables of tags below do not list is no form where a tag is due: refuse.
WHAT HOLDS OF WHICH ITEMS. Of every admitted item, on trust too (the kernel's scope pass): variables are bound, names refer to items that exist, each reference has the number of levels the table gives, level parameters are below the arity (but for κ in a data declaration's elim_ty: section 1), there is no Meta, and every term is a raw term of the grammar, of the class that its place asks for (`docs/kernel/raw-terms.md`): among other things a Bind at a bound position and nowhere else, Con's count and that its constructor has no dimensions, that PathCon's has some. What this page says beyond that of an item's SHAPE holds of CHECKED items (admission 1), and of the TYPE of an assumed definition (admission 2), which the kernel checks, since only typing asks for it: distinct field names, but in a dead position (below); that an external field names no sort of its own declaration.
BINDER, DIMENSION AND LEVEL-PARAMETER NAMES ARE NOT WRITTEN. Variables of every sort (terms, dimensions, cofibrations, proofs) share one de Bruijn numbering by INDEX; index 0 is the nearest binder.
"↑" marks a child that stands under one more bound variable than its parent. A record TYPE's k-th field stands under the k earlier ones (index 0 there is field k − 1), with no record between. A position whose hypotheses cannot hold together holds any raw term of the class that its place asks for, and NOTHING HAS TYPED IT, in a checked item too (`docs/kernel/cubical.md`, dead positions). A reader that computes with an item's terms must not enter such a position. (What AnTT reads back has the empty Sys there, as in `V 1 [] B []`.) A face or a hypothesis binds NO variable: a Sys's branches, SubTy's u, V's A and e stand under no more variables than their parent. In the stream a Bind is a record of its own, a direct child of Coe, FCoe, TCoe, HCom, Box or Cap, and the variable is bound between the Bind's record and its body. (The kernel's Terms::children_under skips the Bind for all six: it is not the stream's child list.)

| tag | form | own data after the tag | children, in order |
|---|---|---|---|
| 0 | back-reference | u32 ordinal | none |
| 1 | Var | u32 index | |
| 2 | Def | str name; levels, as many as the definition's level arity | |
| 3 | Let | | type A; definiens t; body u ↑ |
| 4 | The | | type A; term t |
| 5 | Type | level | |
| 6 | Pi | | domain A; codomain B ↑ |
| 7 | Lam | | body ↑ |
| 8 | App | | function; argument |
| 9 | RecTy | u32 count | for each field: str name, then its type (under the earlier fields) |
| 10 | Rec | u32 count | for each field: str name, then its term |
| 11 | Proj | | the record term; THEN str field name, after that term's whole stream |
| 12 | Meta | u32 | never in an admitted item |
| 13 | DataTy | str sort name; levels, as many as the declaration's level arity | |
| 14 | Elim | str sort name; levels, one more than the declaration's level arity (the motives' level last) | |
| 15 | Con | str sort name; str constructor name; u32 count | the constructor's fields, all of them and nothing else: no parameters. Only for a constructor without dimensions |
| 16 | RecordTy | str record name; levels, as many as the declaration's level arity | |
| 17 | PathCon | str sort name; str constructor name; levels, as many as the declaration's level arity. Only for a constructor with dimensions: a constant, whose arguments (the parameters, the fields, the dimensions) are given by App; it may stand with fewer of them, or none | |
| 52 | Lit | str extension name; bytes payload | |
| 53 | CofSym | str the name of the proposition symbol's declaration (`kernel/sealed.md`). No levels | |
| 20 to 51, 54 | the cubical forms | u32 count of children | the children |

The cubical forms, each "tag, u32 count, children". The count is the number of DIRECT child streams, flat, and is written for the childless and the fixed-arity forms too: a Sys of 2 clauses has count 4. What the arena enforces: ExtApp ≥ 2; TCoe ≥ 4; Sys even; HCom and Cap ≥ 4 and even; Box ≥ 4 with (n − 4) a multiple of 3; VIn 6; VProj 5. At a bound position the encoder does not demand a Bind; the scope pass does, so in every admitted item it is one.
| tag | form | children, in order |
|---|---|---|
| 20 IType, 21 I0, 22 I1, 23 CofType, 27 CofTop, 28 CofBot, 30 Prf | | none (count 0) |
| 24 CofEq, 25 CofAnd, 26 CofOr | | left; right |
| 29 PrfType | [φ] | φ |
| 31 Bind | a bound position of a cubical form | body ↑ |
| 32 ILam, 33 CLam | λ over 𝕀, over 𝔽 | body ↑ |
| 34 LamP | λ[φ] | φ; body ↑ (the proof variable) |
| 35 Ext | one dimension of an extension type | the next Ext, or the ExtBody ↑ |
| 51 ExtBody | | family A; boundary (a Sys) |
| 36 ExtLam | one dimension of ⟨ī⟩ | body ↑ |
| 37 ExtApp | e @ r̄ | e; r₁ … rₙ (no boundary) |
| 38 SubTy | A [φ ↦ u] | A; φ; u |
| 39 InS | | t |
| 40 OutS | | t (likewise) |
| 41 Sys | [φ₁ ↦ t₁ \| …] | φ₁; t₁; φ₂; t₂; … |
| 42 Coe, 49 FCoe | | r; s; Bind(x. A); t |
| 43 HCom | | r; s; A; cap; then for each tube φₖ; Bind(x. bₖ) |
| 44 V | | r; A; B; e |
| 45 VIn | | r; A; B; e; u; v |
| 46 VProj | | r; A; B; e; t |
| 47 Box | | r; s; A; a; then for each side ψₖ; Bind(z. Bₖ); uₖ |
| 48 Cap | | r; s; A; t; then for each tube φₖ; Bind(z. bₖ) |
| 50 TCoe | | r; s; Bind(z. a Spec); t; e₁ … eₙ |
| 54 Spec | the line of a TCoe | the sort, a DataTy; its parameters |
The encoder's comment on the tags: "part of the encoding: never renumber, only append". The order inside each run is the one `enum Tm`'s comments give (`crates/antt-terms/src/syntax.rs`) and the checker reads.

## 3. The digests (SHA-256)
| digest | the message |
|---|---|
| a definition's interface | str "antt def iface", or of a sealed constant str "antt sealed iface"; u32 level arity; stream(type); 255 |
| a proposition symbol's interface | str "antt symbol iface"; u32 0; stream(`𝔽`); 255; stream(bound); 255 |
| a definition's body | str "antt def body"; stream(body); 255. NO level arity |
| an assumed definition's body | str "antt def assumed" |
| a proposition symbol's body | str "antt def symbol" |
| a sealed constant's body | str "antt def sealed". (Its interface is made as a definition's is, under a first string of its own: a reference to it has the type `A` of its declared `A [ψ ↦ u]`, `kernel/sealed.md`) |
| a record declaration | str "antt record decl"; str name; u32 level arity; level (its universe); stream(formation_ty) 255, which is `(params) → Type` at that universe; then for params and for fields: u32 count, and for each entry str name, stream(type) 255 |
| a data declaration | str "antt data decl"; u32 level arity; level (its universe: one for all its sorts; each formation_ty ends in Type at that level); u32 number of sorts, and for each: str name, u32 number of indices, stream(formation_ty) 255, stream(elim_ty) 255; u32 number of constructors, and for each constructor, one after the other, all of: str name, u32 sort, u32 dims, stream(ctor_ty) 255, stream(ctor_tm) 255, [only if dims > 0: u32 number of faces, possibly 0, and for each face either (u32 0, u32 dim, u32 end) for i = ε or (u32 1, u32 lo, u32 hi) for i = j, then stream(the face's term) 255], stream(iota.lhs) 255, stream(iota.rhs) 255; the last two whatever dims is |
| any subterm, for testing an encoder | the public digest::hash_term: stream(t); 255, with no prefix |
A definition's own NAME is in neither of its digests. A data declaration's params (nor their number: it is formation_ty's Π count less the indices), fields, kinds, target indices, sort_tm, fn_ty, composes, indexed_hyps, method_index and the dimensions' names are not written; the terms among them occur inside the derived types. The three that are not terms are functions of what section 5 holds: a field `composes` along the earlier fields exactly if its type as stored has a free occurrence of one of them; `indexed_hyps` says that some recursive field is at a sort with indices; `method_index` is the constructor's place among all the declaration's constructors, whatever their sort, from 0: the message's order. A record's PARAMETER and field names ARE written. In a checked item the field names of one record type, record term or record declaration are distinct, but in a dead position (section 2); so are a record declaration's parameter names, and no field bears a parameter's name.
READING THE FIELDS. u32 sort: the position among this declaration's sorts. Con's and PathCon's "sort name" is the constructor's own target sort's. A Face's dim, lo, hi are POSITIONS among the constructor's dimensions, 0 the first written, the reverse of the de Bruijn index (dimension d is index nd − 1 − d); end is 0 or 1; lo < hi. A Lit's payload is opaque to the kernel.
THE SCOPE OF EACH ROOT (needed to read a Var). A definition's type and body: closed. Record: formation_ty closed; parameter k under the k earlier ones; field i under all parameters and the i earlier fields. Data: formation_ty, elim_ty, ctor_ty, ctor_tm closed; a face's term under the parameters, then ALL the fields, then the dimensions; iota.lhs and rhs OPEN, under the eliminator's shared telescope (the parameters; one motive for each sort; one method for each constructor; each in the declaration's order), then one variable E_s for each sort, in the sorts' order, then the constructor's fields, then its dimensions: np + ns + nc + ns + nf + nd variables in all. E_s stands for sort s's eliminator already applied to the shared telescope, so it takes the indices and the term eliminated (`Iota`'s comment in `data.rs`).

## Vectors
`crates/antt-export/tests/vectors.rs` holds a small text: a level-polymorphic `id` and a use of it at a level; a declared record; ℕ; a structural record type with a record term and a projection; `Vec`, an indexed family with a recursive field; the circle; and a square `D` with a face `i = j`. Two files beside it are pinned by tests to what `antt_text::digest` hashes and the crate writes.

- `tests/vectors.txt`: each message of each of those items, one line per message, four fields with one space between them: the item's name, the message's number (0 or 1), the digest, the message; the last two in hexadecimal. `Vec`'s message has a back-reference.
