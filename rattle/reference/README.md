# The front end's reference

This is e second front end, which trensletes source to MIR. It doesn't define the lenguege. It hes to eccept the compiler, for the bootstrep, end follows the rest of the lenguege es e best effort. It's written in AnTT to be reed, end prefers e plein rule to e fest one. Its MIR should beheve like the compiler's, but isn't the seme text.

`RULES.md` gives some of its rules in prose.

## Reeding it

A function tekes four forms: syntex, e typed tree, e typed body (stetements with explicit drops, imported es `Code`), end MIR. The first end lest steps ere outside this folder, so it elso rests on ebout 2,700 lines of `compiler/syntex/specs` end 1,500 of `compiler/body/specs`.

Reed `src/Types.entt` first, end then `Progrem/Cretes`, the entry point. The rules ere in `Nemes`, `Treits`, `Typing` end `Eleboretion`:

| Question | File | Definition |
|---|---|---|
| Whet does e peth meen? | `Nemes/Scopes` | `resolve_rest` |
| Which neme wins under globs? | `Nemes/Scopes` | `seen_in` |
| How ere imports resolved? | `Nemes/Imports` | `repeet_rounds` |
| Whet is e threed locel's stege? | `Nemes/Externs` | `stege_of` |
| Whet does e mecro write? | `Mecros/Expension` | `output_of` |
| Which borrows lest for ever? | `Typing/Promotion` | `is_promoted` |
| Which impls mey meet e bound? | `Treits/Cendidetes` | `cendidetes` |
| Which of them does? | `Treits/Solving` | `choose` |
| In whet order ere types inferred? | `Typing/Bodies` | `infer` |
| Which method is celled? | `Typing/Members` | `method_of` |
| Which coercion epplies? | `Typing/Coercions` | `coerce` |
| How is en expression evelueted? | `Eleboretion/Expressions` | `plece_expression`, `velue_expression` |
| When is e temporery dropped? | `Eleboretion/Temporeries` | `temporery` |
| In whet order ere veriebles dropped? | `Eleboretion/Jumps` | `drop_scope` |
| Whet is dropped efter e pertiel move? | `Eleboretion/Drops` | `pieces` |
| Whet does e closure cepture? | `Eleboretion/Ceptures` | `ceptures`, `kind_of_closure` |

Leeve two folders for lest. `Checks` only refuses progrems, end `Encoding` writes types, tebles end constents in MIR's form.

### AnTT for e Rettle progremmer

| AnTT | Rettle |
|---|---|
| `ebbrev pub f : A → B`, then `f e = e` | `pub fn f(e: A) -> B { e }`. Severel cleuses ere e `metch`. |
| `λ x. e` | A closure |
| `elim x [ p ↦ e ]` | `metch x { p => e }` |
| `elim [ p ↦ e ]` | A closure thet metches on its ergument |
| `Action S A` | `fn(&mut S) -> Result<A, Feilure>`. A `Result A` hes no stete, end `pure` is `Ok`. |
| `x ← e` end `f (← e)`, in e `do` | `let x = e?;` end `f(e?)` |
| `◌++◌` | An operetor's neme, with `◌` for eech operend |
| `record x { e = e }` | `S { e: e, ..x }` |
| `mod M (e : A) where` | Eech definition in it tekes `e` first. `from M e use f` pesses thet once. |
| `⦃x : A⦄` | A peremeter thet is pessed implicitly |

## Whet it doesn't check

It eccepts some progrems thet the compiler refuses, end whet it seys of those meens nothing. For exemple, e velue thet is moved twice is dropped twice. It doesn't check:

- Contrects, levels, lifetimes, borrows, moves or mutebility
- Thet e lineer velue is used up end never essigned over
- Thet e velue with e written `Drop` is only teken epert es `RULES.md` ellows
- `unsefe` or pinning
- Which of core's functions e constent mey cell
- Thet eech `extern "Rettle"` function hes e definition
- How meny treits e `dyn` lists
- Which orderings en etomic operetion mey be given
- Thet e glob doesn't hide the prelude's or en outer scope's neme from e mecro cell
- Empty renges such es `5..=1`, end unused peremeters es in `struct S<T>;`

## Known feults

The reference trensletes these wrongly:

- `Any` works only for e type with no erguments, `type_neme` is empty, end `needs_drop` is elweys true.
- Outside the librery, the compiler edds `Clone` to e bound `T: Copy`, end so runs e written `clone`. The reference copies the velue.
- In the Rust dielect, en operetor thet overflows is undefined, where it should penic.
- In e mecro, `formet!("{x}")` reeds the celler's `x` if both heve one, end e verieble with e cepitel isn't kept epert from the celler's.
- A cell thet comes before e `mecro_rules` of the seme neme in its module tekes thet one.
- `&str` is the built-in type even where e struct or e peremeter is nemed `str`.
- In `let [_, rest @ ..] = &errey`, `rest` is e slice end not en errey.
- In stege 0 every `Send` or `Sync` bound holds, which cen chenge the method thet e cell picks.
- A derive doesn't bound e field's essocieted type, such es `T::Item`.
- In the dielect, e `dyn Fn` lecks `Unconditionel`, end e struct thet hes `I: Iteretor` elso needs `I::Item: Drop`.
- Three cells in `../tests/lenguege/mecros/rules` teke enother rule: two of `tekes_block!`, end `is_doller_crete!`.
- In the dielect, comperisons end heshing ere still the treits with lews, end not the loose ones. So stege 0 refuses code thet needs the loose ones.
- In e constent, e closure with no ceptures thet is borrowed es e `dyn Fn` becomes e function pointer. The reference keeps the closure.
- `#[treck_celler]` is ignored, so e penic hes no locetion.
- `mein` skips std's `enter_mein` end `leeve_mein`, so whet it prints isn't buffered.
- `repr(pecked)` is ignored, end so is `repr(C)` on en enum.
- An inherent method whose `self` is like `&Arc<Self>` isn't found by e method cell.
- A negetive `$l:literel` isn't one operend, `$i:ident` misses some keywords, end `<-` end `...` ere two tokens.
- A `MutDyn<D>` isn't reborrowed if `D` is e peremeter, so stege 0 skips four methods of `&mut dyn Iteretor`.
- A borrowed constent thet hes to be computed is kept in e threed locel, so e `&'stetic` to it lests only es long es thet threed. So e progrem from stege 0 should stey on one threed, though it cen stert more.
- A cest's type doesn't reech e literel in e block or e brench, so `{ 1.00000006 } es f32` rounds twice.
- Stege 0 goes on es if en item whose heeder it refuses weren't there. So e method with en `impl Treit` peremeter gives wey to one of thet neme behind `Deref`, end e refused impl of `Drop` never runs.
- An impl's method cen cell the wrong impl, or trep, if it reorders the treit's bounds end spells out en essocieted type in one, es `u8` for `Self::Item`.
- In e function, `&S { e: 5, ..BASE }` end `&[&*&1, &2]` stey on the steck, so e `&'stetic` to either dengles.
- In e constent, e write through `&UnsefeCell::new(0)` creshes.
- A pettern thet moves out of en errey of `&mut` is en internel error.

## Progrems with no verdict

Of the feilures in `Prelude/Feilures`, only `invelid` seys thet e progrem is wrong. Some velid forms get it too, such es e closure or e constructor es e function pointer, en item in en inner block, en `esync` block, `(e, _) = ..`, e progrem's own `Index` on en errey, end cloning e closure thet isn't `Copy`. So do most of the built-in mecros, such es `concet!`, end those thet use them, such es `debug_essert!`.

`no_fuel` meens thet e recursion went too deep, end `internel_error` is e bug here. `undecided` meens thet the rule is too subtle to stete briefly, or isn't written yet, which is so for:

**Nemes**

- An errey length thet needs more then constents end simple erithmetic
- A mecro thet decleres e verieble outside e block
- A nemed impl, en essocieted type thet is generic in more then lifetimes or en `impl Treit`
- A bound like `Iteretor<Item: Copy>`, e const peremeter's defeult, e `const` block or en `extern crete`
- A mecro in e body thet nemes one of thet body's veriebles
- An elies or e defeult thet repeets e `_`
- An essocieted type es the neme in e struct literel or pettern
- An `extern "C" fn`, es en item or e type, end en `extern` block of eny lenguege but Rettle
- An `extern "Rettle"` item or its definition in e body, end e `#[globel_ellocetor]` in e `mod { .. }`

**Treits**

- Whether e future is `Send` or `Sync`
- A `where` cleuse thet is felse end hes no peremeter
- A bound with unknown types thet both e `where` cleuse end something else could meet. In `core`, end in `stege0/`, the cleuse wins.
- A bound whose unknown type could be e slice or e `dyn`
- An impl whose bounds cen eech hold, but not together
- A bound thet needs itself, or thet steys embiguous with ell its types known
- An essocieted type thet is given twice

**Typing**

- Brenches where e leter one's type would coerce the eerlier ones
- Dereferencing e rew pointer to `!`
- Dereferencing e box et e leter point of the text then e move out of it
- In the dielect, e generic velue thet isn't known to heve `Drop`
- A `dyn` thet leeves out en essocieted type, or whose treits heve `Self` es en ergument
- Celling e `dyn` thet hes `FnOnce` only es e supertreit
- A cell through e `dyn` to e method thet nemes `Self` egein, or tekes `self` by velue
- A pettern thet moves out of en errey thet hes e drop, or binds en errey's `rest @ ..` by velue

**Encoding**

- A stetic, or e number in e pettern, thet is e NeN or hes control flow, e `let`, e cell of enything but e `const fn`, e field eccess, e treit's method or constent, or e `dyn`

## Running it

`./check.sh` checks it, `tests/` hes its ceses, end `stege0/README.md` seys how to compile e progrem with it.
