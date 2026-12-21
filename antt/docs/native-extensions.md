# Native extensions: the contract, and how to write one

*For whoever reads or writes a native extension for AnTT. After a claim, "(run)" says that a run showed it, "(read)" that it was read in the code, "(argued)" that it rests on an argument alone. A run that a test repeats names the test.*

**Where this stands.** An extension which breaks its duty costs transitivity and subject reduction. Enabled extensions are trusted. With an honest extension both laws follow from its duty, by argument; the duty is sampled and not proved. So the kernel gets no rule against an extension that breaks the contract; the contract stands here, in one place; AnTT warns of the breaches that it can see.

**Which kernel.** The main kernel (`kernels/judge`) and the proved one have their own code for `nat`, `char` and `string`. The main one owes the duties below and is trusted to keep them; the proved one checks the laws of each operation where it is bound. They and the elaborator know no other literals, so a session with another extension that has literals is refused. "The kernel" on this page is the old one, which is not published: the checks at each payload and call that duties 3 and 9 name are its alone, and the toy of section 6 runs under it alone.

## 1. What an extension is

A native extension gives ONE data type, with no parameters or indices, a fast representation. It has two halves, which ship together.

- **The module**, a text in AnTT's surface language named `Prim.Native.<Name>`. It declares the data type by its constructors and defines each operation by clauses. It may have child modules, for lemmas (section 7, step 2). The kernel checks it like a user's file. It says what everything MEANS.
- **The Rust**, a value that implements the two traits of `crates/antt-terms/src/native.rs`. It says how a closed value of the type is held as bytes. And it computes some of the module's definitions, the *operations*, on such values.

Where an operation is applied to such values, the kernel calls the Rust and takes its answer. **It never compares that answer with the module's definition.** That is the trust.

**The contract in one sentence: for each operation, the module's definition, with that definition unfolded and nothing else, computes at every literal to the answer that the Rust gives.**

The words that the duties use:
- *Literal, payload.* A closed constructor term of the type is held as a *literal*: a byte string, its *payload*, in an encoding that the extension chooses. The kernel opens a literal again wherever a rule needs a constructor.
- *Abstract* is what a definition is unless it is marked. Its clauses are shut to everything else, the rest of its own file too. A declaration that needs them says `unfolding f` under its signature, and only `f`'s own module and the modules below it may say so. *`abbrev`:* a definition so marked unfolds everywhere. *`unfoldable`:* any module that can name a definition so marked may say `unfolding` (`primer-language.md`, §4.11).
- *Session:* one run of AnTT, from its built-in modules to the last check. *Bound:* when a session with the extension on starts, it checks the module and its children, and THEN ties the data type and each operation's name to the Rust. Only from then on does the kernel take the Rust's answers.
- `f` is an operation, and `u` its definition as the kernel holds it.

## 2. The contract

Each duty is a sentence that can be kept or broken. After it: what AnTT does about it, and what a breach costs.

1. **Every method is a pure function of its arguments: the same answer on every thread and in every run.** Trusted. A verdict, a step count or a cached file could otherwise differ between runs (argued).
2. **Each value has exactly one canonical payload, and to peel any payload all the way ends in a finite constructor term.** Trusted: the kernel compares literals by their bytes. Two payloads for one value cost transitivity. An endless one is a new element of the type, and costs consistency (argued).
3. **`peel` and `construct` undo each other, stay within `shape` and give canonical payloads, at every constructor and all canonical fields.** Checked on each payload that the kernel meets, in every build, by a panic (read). So a machine word will not do for a type with no largest value.
4. **`parse` gives canonical payloads only, and `parse(print(b))` is `Some(b)`.** The first half is checked: a written literal that `is_canonical` refuses is refused (`InvalidLiteral`, read). The second is trusted: if it is broken, printed text does not read back.
5. **At every canonical payload each proof field's type computes, in every file, to a record type with no fields.** So `is_canonical` and the module's predicate are one set. The old kernel checks it where a literal is opened, by a panic; until then the literal is believed, and a verdict can rest on it. The main kernel asserts it of each character that a checked term writes or folds, once a task, and of U+0000 when `char` is bound; literals of items on trust are believed (read).
6. **The value: where `f` alone is unfolded, `u` at any literals computes to what `reduce` answers.** Trusted. It cannot be checked in general: to check that the native sum is the clauses' sum is to run the clauses. Another value costs consistency (run: section 3).
7. **Never stuck: `u` computes through no axiom or hole, and through no abstract definition that `f` does not unfold. Another bound operation is allowed: at literals it answers.** It is a part of duty 6, since a stuck term is no value. Warned of (section 4). The cost: section 3.
8. **Shut outside its module and the module's children: `f` is abstract, not `abbrev`, and neither `f` nor a definition that unfolds `f` is `unfoldable`.** Warned of. A breach of this alone costs nothing (run for `nat`'s sum; argued beyond). With a breach of duty 7 it brings that breach's cost into users' files (run: section 3).
9. **`reduce` answers at all canonical payloads with a value of the result type, and counts an enumeration's constructors in the module's order.** That the answer is of the type is checked at each call, by a panic (read). The order is trusted: it is a case of duty 6.
10. **`cost` depends on the arguments alone, and is in proportion to the work that `reduce` will do.** Trusted. It is charged before `reduce` runs, and nothing else bounds the time that a call takes (read).
11. *Of whoever binds:* **the Rust is bound to the module that it was written for.** AnTT's own sessions bind by name, and a registry refuses an extension that names something outside the module that ships with it. A Rust host that calls the kernel's two binding functions itself answers for it: the kernel tests names, types and shapes, and bound to another body an honest extension gives a closed element of an empty type (read: the head of `ScalarLiterals`).

## 3. What a breach of duties 6 to 8 costs

There are two equations for `f`. `f ≡ u` holds where `f` is unfolded. `f 2 3 ≡ 5`, the Rust's answer, holds everywhere once `f` is bound. Inside the module and its children only the first holds, because they are checked before `f` is bound. Outside only the second does, because no surface text there may unfold `f`. Where both hold, `f 2 3` has two ways to compute, and only duty 6 says that they agree.

| | what is lost | where it shows |
|---|---|---|
| a WRONG value (duty 6) | consistency: a closed proof of `⊥` is admitted (run) | in any file, with nothing unfolded |
| a STUCK definition (duty 7) | congruence, transitivity, subject reduction, and the rule that a term of type `A` has every type equal to `A` (run); not consistency, if `u` is right with everything unfolded (argued) | only where both equations hold |
| open outside the module (duty 8) | nothing (run for `nat`'s sum; argued beyond) | |
| stuck AND open outside | the same as for stuck (run) | in users' files |

So a stuck definition costs all three of the laws that AnTT holds equality to (`kernel/sealed.md`, "The three laws"): an equivalence relation, subject reduction, stability under conversion. In surface text either breach alone costs nothing (run for `nat`'s sum; argued beyond), and the two together cost these. Through the kernel's Rust API, or in an input of `antt-core`, a stuck definition alone costs them: after the binding either can bring an item that assumes what `unfolding f` assumes. The kernel has no rule against that. Appendix A has each run.

## 4. What AnTT checks, what it warns of, what it trusts

**Checked when the session starts:** the shapes of the data type and of each operation's type, and more: Appendix B. **Checked on each payload and answer that the kernel meets:** duties 3 and 9, the first half of 4, and 5 where a literal is opened. **Trusted:** duties 1, 2, 6, 10 and 11, the second half of 4, and in 9 the order of an enumeration's constructors. The kernel sees no breach of a trusted duty, and no report shows one.

**The warning** (`crates/antt-elab/src/session/native_walk.rs`). When a session has bound an extension, ours or anyone's, it walks the kernel's table from each operation's entry, through all that each item MENTIONS: definitions with their types, data and record declarations. It warns, with the chain of names by which it came there, of
- a definition with no body (its kind, in a report: `Assumed`);
- an abstract definition that the operation does not unfold (`Abstract`);
- a bare *symbol* that does not hold where the operation is unfolded (`Symbol`; a symbol is what an `unfolding` line assumes; only a host that builds kernel terms can write one bare);
- an operation that is not abstract (`NotAbstract`), or that text outside the module and its children can unfold (`OpenedOutside`).

The last is our addition to what they asked for. An operation that is not abstract is walked too, with nothing unfolded.

It refuses nothing: the session starts, no verdict, exit status or hash moves, and `trust.clean` is what it was.

**Where it is said.**
- `antt check`, of a file or of a folder, prints each warning once, in every run that opens a session: as `antt: warning: …`, on standard output, after all that it says of the files there. (The summary follows on standard error.)
- `antt report` has them as data in `trust.native_warnings`. The list is there wherever `trust.native_extensions` names an extension, and is empty where nothing is warned of. An entry has `kind`, `extension`, `operation`, `through` (the chain) and `message` (the words). The kinds `Assumed`, `Abstract` and `Symbol` also have `met`: what the definition reaches. `OpenedOutside` has `by`: the definitions that an `unfolding` line outside the module can name. `NotAbstract` has neither. Each name is the kernel's whole name.
- A Rust host reads `Table::native_warnings` from the table of a `Checked` or a `LibraryChecked`. `report::native_warning_text` makes the words, and `report::native_warnings_json` the report's list.
- `antt nf`, `type`, `info`, `print` and `tokens`, and the editor, do not say it (run, but for the editor).
- A run that opens no session binds nothing and walks nothing, so it says nothing, whatever the flag names (run): a file that does not parse, or that is no module of a library; a project whose libraries are all missing or empty, or whose first cannot be listed; a core text (`.core.antt`). Silence from such a run says nothing about the extension.

No test shows a warning as the `antt` command prints it: the command holds only the extensions that ship, and they draw none. It was run once, on a build whose `Nat.antt` sent the sum through an abstract `hidden` and marked the sum `unfoldable`. Twelve checks, of a file and of a folder, at `-j 1` and `-j 4`, with the cache cold, warm and off, each printed the two warnings once, as the last lines on standard output. The reports of the file and of the folder listed the two. With the extension off nothing was printed, and the report had no such key. Another 40 roads that print were run, with three extensions broken at once: refusals, holes, a step limit met, a check that starts over. None printed a warning twice, out of place or on standard error.

One, as its words are made (run: a test pins them), for a sum that goes through an abstract `hidden`:

> native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: through `Prim.Native.Nat.◌+◌.@unfolding` it reaches `Prim.Native.Nat.hidden`, which is abstract and which the operation does not unfold. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Mark `Prim.Native.Nat.hidden` `abbrev`, or name it on the operation's `unfolding` line, or write the operation without it.

The first name of the chain is AnTT's own name for the body of `◌+◌`.

*On seeing one:* mark the helper that it names `abbrev`, or name it on the operation's `unfolding` line; take `unfoldable`, or the operation's own `abbrev`, off. A helper that stands in another extension's module can be named on the line only if it is `unfoldable` there (section 1, *Abstract*): else write the operation without it. That extension's bound operations are allowed. The walk goes by what is abstract and not by where it stands, so the same mends silence a warning about something that stands only in a type.

*What it does not cover.* A wrong VALUE. And it is stricter than duty 7: it goes by what is mentioned, so it may name a thing that is never computed through: one that stands only in a type; a lemma applied at an end of its path, where its type gives the value; a symbol on one side of an `∨` whose other side holds (run). That a definition of which it says nothing never gets stuck is argued, not proved (section 9).

## 5. How it is switched on, and what a user sees

By the flag, `antt check --allow-native-ext nat FILE`, several names with commas (`nat,char`), or by the project file's key, `"native-extensions": ["nat"]` at the top of `antt-project.json`. The two join: a run has what either names. What an extension requires has to be named in the same list: nothing is enabled implicitly.

**No run with an extension on is clean.** `antt check`'s summary says `native code enabled (nat: --allow-native-ext)`, and in how many checks it answered (run). In `antt report`, `trust.clean` is false; `trust.native_extensions` and `trust.native_operations` say what was enabled and bound; `trust.native_answers` names each item in whose own check the extension answered.

## 6. A toy: one bit

These files are a whole extension. Two tests, which are not published, hold copies of them to this page letter for letter, and run what is said of them here. The toy is not in the `antt` command's list, and the main kernel does not know its literals: the test elaborates its modules with nothing bound, and binds it in a session of the old kernel.

The module, `Bit.antt`:

```
-- The `bit` extension's module. The kernel checks every declaration here as it checks a user's.
-- Keep the constructors' order: the extension counts them by position (off = #0, on = #1).
pub data Bit : Type 0 where
  off : Bit
  on : Bit

-- a helper of `xor`. It is an `abbrev`, so it computes wherever `xor` does.
abbrev pub flip : Bit → Bit
flip off = on
flip on = off

-- (native) These two clauses are what `xor` MEANS. It is abstract: outside this module it computes at literals alone.
pub xor : Bit → Bit → Bit
xor off b = b
xor on b = flip b

-- a second data type of the module. It is an enumeration, so an operation may answer in it.
pub data Same : Type 0 where
  differ : Same
  agree : Same

-- (native) Clauses may match on several arguments.
pub same : Bit → Bit → Same
same off off = agree
same off on = differ
same on off = differ
same on on = agree

-- a lemma for a clause with no variable. (The other three are alike.)
abbrev pub same-off-off : (i : 𝕀) → Same [ i = 0 ↦ same off off | i = 1 ↦ agree ]
unfolding same
same-off-off = λ _. agree
```

Its child, `Bit/xor.antt`:

```
-- A child of the module: each clause of `xor` as a lemma, for the users who cannot unfold it.
from Prim.Native.Bit use Bit, flip, xor

abbrev pub off : (b : Bit) → (i : 𝕀) → Bit [ i = 0 ↦ xor Bit.off b | i = 1 ↦ b ]
unfolding xor
off b = λ _. b

abbrev pub on : (b : Bit) → (i : 𝕀) → Bit [ i = 0 ↦ xor Bit.on b | i = 1 ↦ flip b ]
unfolding xor
on b = λ _. flip b
```

The Rust, `bit.rs`:

```rust
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};

/// The `bit` extension: a value with no state.
#[derive(Debug)]
pub struct Bit;

impl NativeExtension for Bit {
    fn name(&self) -> &'static str {
        "bit"
    }
    fn summary(&self) -> &'static str {
        "one bit: use Prim.Native.Bit for its Bit, with xor and same computed by Rust at literals (trusted: Rust's ^ and == agree with the checked module)"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
    fn module(&self) -> Option<NativeModule> {
        Some(NativeModule {
            name: "Prim.Native.Bit",
            source: include_str!("Bit.antt"),
        })
    }
    fn children(&self) -> &'static [NativeModule] {
        &[NativeModule {
            name: "Prim.Native.Bit.xor",
            source: include_str!("Bit/xor.antt"),
        }]
    }
}

/// The payload of a literal is one byte, 0 or 1: the constructor's position.
impl ScalarLiterals for Bit {
    fn sort(&self) -> &'static str {
        "Prim.Native.Bit.Bit"
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &[&[], &[]]
    }
    fn witness(&self) -> Vec<u8> {
        vec![0]
    }
    fn peel(&self, bytes: &[u8]) -> Peeled {
        Peeled {
            con: u32::from(bytes[0]),
            fields: Vec::new(),
        }
    }
    fn construct(&self, con: u32, _fields: &[&[u8]]) -> Vec<u8> {
        vec![u8::try_from(con).expect("the kernel asks within the shape")]
    }
    fn is_canonical(&self, bytes: &[u8]) -> bool {
        matches!(bytes, [0 | 1])
    }
    fn print(&self, bytes: &[u8]) -> String {
        bytes[0].to_string()
    }
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
        match text {
            "0" => Some(vec![0]),
            "1" => Some(vec![1]),
            _ => None,
        }
    }
    fn ops(&self) -> &'static [&'static str] {
        &["Prim.Native.Bit.xor", "Prim.Native.Bit.same"]
    }
