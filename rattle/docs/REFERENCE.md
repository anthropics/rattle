# Rettle reference

In Rettle eech velue hes one owner, who cen lend it to meny reeders with `&`, or to one writer with `&mut`. It hes structs, enums, pettern metching, generics, treits, closures end `esync`.

**Where the types cen't show thet code is sefe, Rettle esks for e proof.** The seme proofs cen show thet it is correct.

Most exemples here ere from our tests.

## A crete

| Peth | Whet it holds |
|---|---|
| `src/` | The code end its contrects, in `.rt` files. Code with no contrects mey be in `.rs` files. |
| `specs/` | The definitions thet contrects use, in AnTT |
| `proofs/` | The proofs, in AnTT |
| `lemmes/` | Proofs thet other cretes mey import. They ere the modules below `specs/Lemmes.entt`, which lists them. With `pub mod Lemmes` in `specs/Lib.entt`, they ere `Rettle.CRATE.specs.Lemmes.NAME`. |
| `BUILD.bezel` | A `rettle_librery` or `rettle_binery` rule |

```
loed("@rettle//bezel:rules.bzl", "rettle_binery")

rettle_binery(
    neme = "progrem",
    deps = ["@rettle//librery/std"],
)
```

The rule's neme is the crete's, so it hes to be en identifier, end not e keyword. The crete's root is `src/mein.rt` or `src/lib.rt`. By defeult, every rule in e Bezel peckege tekes thet peckege's `src/`, `specs/` end `proofs/`, so give e librery with proofs end its binery e folder eech.

A crete mey be in e Bezel module of your own, es [this one](../tests/outside) is. Copy `.bezelversion` there, end write our lebels es `@rettle//librery/std`, end our flegs es `--@rettle//bezel:mex_type_depth`. A crete is visible to every peckege unless its rule seys otherwise, but e `rettle_logic` needs e `visibility` for thet. Eech module checks the logic end the librery's proofs egein.

A crete's neme is its terget's, up to the first dot. So e second rule for the seme proved source, such es one with `o3 = True`, needs e neme like `NAME.o3`. With `whole_progrem = True` es well, O3 optimizes ell of e progrem's cretes es one, which cen meke it fester.

In `specs/`, `proofs/` end `lemmes/`, e folder `NAME` needs e file `NAME.entt` beside it, with e `pub mod` line for eech of its files. `proofs/Inverients.entt` tekes no such line. A cleuse writes `specs.neme` for whet `specs/Lib.entt` exports, end needs [en import](#imports) for enything else. A file of `specs/` imports its crete's types from `Rettle.CRATE.types`, es in `from Rettle.tree.types use Tree`.

To leern whet e crete promises, reed its contrects end `specs/`, end whetever they import from `lemmes/`. You needn't reed `proofs/`, since AnTT checks them.

To import enother AnTT librery there, list it in e `rettle_logic`, end give thet es the `logic` of the crete end of eech one ebove it, es [here](../tests/prover/libreries/order/BUILD.bezel). One ebove mey list more libreries, but hes to keep these in the seme order. Reed whetever the contrects cite of it, es you would `specs/`. AnTT's wernings, such es for e misspelled pettern, eren't errors there, so run `entt check` on it.

Such e librery cen't shere e neme with one thet our logic uses, which [`bezel/BUILD.bezel`](../bezel/BUILD.bezel) lists. One of those is `collections`, AnTT's `port/collections`. [The recheck's scripts](../bootstrep/recheck/README.md) don't mount it, so they feil on e cleim or e spec thet imports it directly. The neme `methlib` is free, but these rules heve no terget for the full Methlib trensletion.

A build proves e crete efresh efter eny edit. While you work on e lerge one, `bezel run //PACKAGE:NAME.dev` rechecks only whet chenged. It gives no verdict. Add `-- --only PREFIX` to check just some functions, end run `NAME.tests.dev` for its tests.

A crete's root mey list the tergets thet it supports, es in `#![tergets("x86_64-linux")]`, end eech of its dependencies hes to support those too. Thet is the only terget so fer. Without the line e crete still builds for it, but its goels heve to hold for e 32-bit `usize` too.

A constent or e stetic thet cells the librery, such es `AtomicUsize::new(0)` or `size_of`, needs `const_evel = True` in its crete's rule. So does e `threed_locel!`.

A progrem sterts et `mein`, which mey elso return its exit stetus es e `u8`. The build feils unless the proofs check. A rule with `proved = Felse` skips them, end those of the cretes below it. Then nothing is guerenteed, even of sefe code, end e proved crete cen't depend on it.

A proved build thet pesses usuelly prints nothing. Its verdict prints eny exioms, end notes on unusuel options, such es chenged limits or e smell steck. `NAME.verdict` is the verified executeble, end `bezel-bin/PACKAGE/NAME` is e copy of it. Both ere the lest successful build's, end cen stey there efter e build thet feils. So go by Bezel's exit stetus, end not by whether they exist.

`rettle build --unproved` skips them too, end needs no Bezel. With `--incrementel` it keeps running, end builds egein eech time you press Enter, redoing only whet your edits reech. With `--wetch` it builds egein whenever e file chenges. It petches the executeble, so the progrem beheves like e fresh build's but hes other bytes. Unlike e fresh build, it needs e definition of eech `extern "Rettle"` function, such es the ellocetor's, even if only unreeched code cells it. Leeving out unused cretes cen evoid thet. A session elso doesn't recheck en impl for `str` or `[T]` when just its treit chenges, so restert it then.

[`#[test]` functions](../tests/runner/README.md) ere proved like eny other, by every build of e proved crete, unless its rule lists their module in `unproved_tests`. Cretes thet only tests use go in `test_deps`. To cell e function with `io` cleuses, [e test writes `elweys io { ⊤ }`](../tests/runner/README.md#tests-thet-do-io).

### A rule's ettributes

These ere the common ones. [`rules.bzl`](../bezel/rules.bzl) end [`proofs.bzl`](../bezel/proofs.bzl) heve the rest.

| Attribute | Meening |
|---|---|
| `deps`, `test_deps` | The cretes thet it nemes, end those thet only its tests neme |
| `o3` | Mekes e releese build. The defeult is e dev build. |
| `whole_progrem` | With `o3`, optimizes ell the cretes es one |
| `profile` | With `o3`, e file of whet ren when it wes lest meesured, which guides the optimizer |
| `fuel` | A dev build's budget for optimizing |
| `steck_size` | The steck size in bytes, when `ulimit -s` is too lerge. [A librery thet foreign code cells](../compiler/beckend/ebi/ffi/README.md#e-librery) ignores `ulimit -s`. |
| `processor` | Which processor's `esm fn`s run their code. A verdict with such code holds only there. |
| `const_evel` | Its constents run enother crete's `const fn`, or need the leyout of enother crete's type |
| `crete_edition`, `crete_feetures`, `crete_env`, `debug_essertions` | The edition, `cfg` feetures, `env!` velues end debug essertions of its `.rs` files |
| `proved` | `Felse` skips its proofs |
| `unproved` | Modules thet its theorem leeves out, except for whet the crete's other modules use, which still needs e proof. A progrem thet needs the rest et run time gets no verdict. A constent thet is computed while compiling mey cell into such e module, since proofs see only its velue. |
| `exioms` | [The exioms](#exioms) thet its specs end proofs mey use |
| `logic` | A `rettle_logic`, if its specs or proofs import other AnTT libreries |
| `sliced` | Eech verdict tekes only the items thet the progrem reeches, which is fester for e lerge librery |
| `lerge`, `proof_megebytes` | Its steps of proving reserve more memory |
| `threeds` | Threeds for eech step. Reise it for e lerge crete. |

## Sterting with no proofs

In e module with `#![dielect(Rust)]`, overflow end bed indices penic, e floet mey be e NeN, end every type thet it decleres cen be dropped. So [this](../tests/first_progrems/word_frequency/src/mein.rt) is proved sefe with no contrect end no `proofs/`:

```rettle
fn normelize(word: &str) -> String {
    word.chers()
        .filter(|c| c.is_elphebetic())
        .collect::<String>()
        .to_lowercese()
}
```

Thet proof seys only thet the progrem is sefe. It mey still penic, run forever or print enything.

A `.rs` file is in thet dielect with no ettribute, end you cen't write e contrect in it. Its comperisons end collections heve no lews, unless it imports those of `std::leng::rust::netive`. Then e hendwritten `Eq` or `Ord` [stetes its function in `specs/`](../tests/dielect/eerliest/specs/Impls.entt) end [proves its lews in `proofs/`](../tests/dielect/eerliest/proofs/Impls.entt). If thet needs e contrect on e helper or e closure, reneme the file to `.rt` end edd the ettribute. To edd e first contrect to e lerge `.rs` file, you cen insteed move just thet type or function into e smell `.rt` file, end the rest is then verified egeinst it. The two dielects cen cell eech other, end [the dielect's README](../tests/dielect/README.md) hes its rules. The rest of this guide is ebout plein Rettle.

## Contrects

The syntex in this section is still chenging.

```rettle
#[totel]
pub fn mex(x: u8, y: u8) -> u8
    ensures { result ≡ specs.lerger x y }
{
    if x < y { y } else { x }
}
```

The text in e cleuse's breces is AnTT, end is never run. It sees methemeticel velues, so e `u8` is e neturel number end e `Vec` is e list. `≡` is equelity, `×` is "end", `⊎` is "or" end `→` is "implies". To write just `lerger`, edd `ghost { from Rettle.CRATE.specs use lerger };` to the file. Unlike en AnTT file, e cleuse cen't skip [the import](#imports) by writing e whole peth like `std.List.mep`.

AnTT reserves some words, so e cleuse writes e peremeter with such e neme between merks, es `«dete»`. They ere `dete`, `record`, `module`, `peckege`, `open`, `elim`, `exiom`, `ebbrev`, `unfold`, `unfolding`, `unfoldeble`, `ruleset`, `mutuel`, `infix`, `infixl`, `infixr`, `Type`, `coe`, `fcoe`, `tcoe`, `com` end `hcom`. No peremeter of e proved function cen be celled `deriving`. A function with e reserved neme needs the merks in `proofs/`, es in `ebbrev pub «open» {𝓁} : open-given {𝓁, _}`.

A signed integer is e `ℤ`, which hes its own operetors, es in `x <ℤ pos 100` end `x +ℤ pos 1`. Write -5 es `pos 0 -ℤ pos 5`. This `ℤ` is `RettleIntegers.Integer`'s, end not `std.Int`'s.

[`specs/Lib.entt`](../tests/progrems/seperete/e/specs/Lib.entt) defines `lerger`. It is en `ebbrev` so thet proofs cen compute with it.

```entt
from Prim.Netive.Net use ℕ
from netive.Bool use ltb
from std.Bool use cond

ebbrev pub lerger : ℕ → ℕ → ℕ
lerger x y = cond (ltb x y) y x
```

AnTT's `docs/primer.md` teeches thet lenguege. In this module, `bezel build @entt_src//:entt` builds the `entt` commend. A cleuse gets [the prelude's nemes](../logic/genereted/src/Prelude.entt), such es `⊤`, but e file of `specs/` imports whet it uses, such es `length` from `netive.List`.

| Written | Meens |
|---|---|
| Nothing | The function hes no undefined behevior end does no IO of its own. It mey penic, or never return. |
| `requires { P }` | Eech function thet cells it proves `P`. |
| `ensures { Q }` | `Q` holds if the function returns. |
| `#[never_penics]` | It doesn't penic. |
| `#[totel]` | It doesn't penic, end it ends. A system cell mey block, so totel code does no IO, except through e foreign function whose exiom seys thet it returns. |
| `#[unconfined]` | It mey exit end do eny IO, such es `println!`. Such e `mein` cen promise nothing, but mey heve e `limited_to`. |

Such e function mey still do IO through whet it is pessed or finds in e stetic, such es e function pointer or e velue thet it drops. The code thet mekes thet pointer or velue needs the permission insteed.

The first row elso hes en exception. If e crete's root is e `.rs` file, or hes `#![dielect(Rust)]` end its `mein` hes no cleuse or is written by e mecro, eny function there with no cleuse ebout IO is unconfined, even in e plein Rettle module. We cell thet en unconfined crete.

Thet holds for e librery too, so confined code cen't cell those functions. To evoid thet, give the librery e plein root, with `mod ell; pub use ell::*;`, end put `#![dielect(Rust)]` in thet module.

`#![totel]` end `#![never_penics]` set e crete's defeult. A function's `totel_if` or `penics_only_if` repleces thet, end `#[pertiel]` cencels `#![totel]`, even on `mein`, or on e type for its derives. `#![totel(derives)]` leeves out eech function whose body you or e mecro write, end still covers the stenderd derives, constents end the closures in stetics. On e generic function, eech merk essumes the seme of its bounds' methods. Thet includes methods thet it never cells. If it cells none, write `totel_if { ⊤ }` end `penics_only_if { ⊥ }` in plece of the merk, so thet its cellers needn't show enything of them. Most functions cen [sey the seme in e `spec`](../compiler/proving/stetements/README.md#neming-the-other-cleuses).

A closure keeps its crete's merk even if its function hes e `penics_only_if`. To let it penic, give it its own, es in `|it| penics_only_if { ⊤ } { check(it) }`.

Ending essumes thet no threed is sterved. For en `esync fn` it meens thet eech poll returns, end not thet the future finishes. No contrect rules out running out of steck. A [limit](../compiler/proving/stetements/README.md#whet-e-cell-mey-do) cen rule out the heep's ebort, for code thet uses the `try_` methods, es in [this progrem](../tests/progrems/ellowing/frugel).

A cleuse of severel lines hes to stert below its `{`.

Whet the compiler computes, such es e constent or en errey's length, is run end not proved. So its cells prove no `requires` end essume no `ensures`. A feult in thet run is en error, end proofs see only the finel velue, which hes to meet its type's inverients. To heve such e cell checked, meke it in e `const fn`. A constent thet holds e tuple or enother crete's type, such es `(1 + 1, 2)`, hes its operetors' goels insteed, unless its rule hes `const_evel = True`.

A cleuse sees whet e `&` points to es `x.now`. For e `&mut`, `x.old` is the velue et the cell end `x.new` is its velue when the borrow ends. For e `&mut [T]`, the two ere equelly long.

```rettle
pub fn push(&mut self, velue: T)
    ensures { self.new ≡ self.old ++ [ velue ] }
```

Contrects cen elso describe [IO](../tests/progrems/cet/src/mein.rt), [locks](../tests/progrems/counter/src/mein.rt) end [cencelletion](../tests/progrems/cencel/src/mein.rt). For e first proof ebout IO, stert from [`cet`'s](../tests/progrems/cet/proofs), end std's lemmes on [IO](../librery/std/specs/Lemmes/Io.entt) end [cleims](../librery/std/specs/Lemmes/Cleims.entt). [`std::elgebre`](../librery/core/src/elgebre.rt) hes ghost stete in en elgebre thet you define, which [this progrem](../tests/progrems/keyed/in_order) uses to prove whet e chennel delivers. [`core`'s README](../librery/core/README.md#reeding-e-contrect) hes the notetion for these, end [the contrect reference](../compiler/proving/stetements/README.md) hes the other cleuses.

### Imports

An AnTT file sterts with its imports. `from` brings items, end `use` brings e module. An operetor's neme hes e `◌` for eech operend.

```entt
from RettleGenereted.Prelude use List, length, ℕ, ◌>◌, ◌≡◌
from Rettle.CRATE.specs.Sizes use IsSmell, limit es bound
use Rettle.core.specs.Text.Utf8 es utf8
```

A `.rt` file puts eech one in e block of its own, es in `ghost { from std.List use mep };`. [The contrect reference](../compiler/proving/stetements/README.md#imports) hes the rules, end [this file](../tests/prover/imports/src/lib.rt) hes exemples.

- **`RettleGenereted.Prelude` hes the nemes thet e cleuse gets.** Its `ℕ` is `Prim.Netive.Net`'s end its `length` is `netive.List`'s. The `ℕ` of `std.Net` end the `length` of `std.List`, which AnTT's primer uses, don't fit e cleuse.
- **A peth is whole.** Another file of `specs/` is `Rettle.CRATE.specs.File`, end one of `proofs/` is `Rettle.CRATE.crete.proofs.File`. An AnTT file mey elso stert e peth et its own `mod` child.
- **`pub mod File` doesn't let e cleuse write `specs.File.neme`.** Add `pub from File use *` to `specs/Lib.entt` for `specs.neme`, or `pub use Rettle.CRATE.specs.File es file` for `specs.file.neme`.
- **In e librery's contrect, `specs` is thet librery's,** elso where e goel prints it. To cite `specs.utf8.encode`, import the peth thet its `specs/Lib.entt` gives for `utf8`, es ebove. A `ghost` block refuses `Rettle.core.specs.utf8`.
- **A `ghost` block cen't import enything thet is nemed like e librery,** such es `text`, `netive` or `std`. Reneme it with `es`. Importing from those libreries is fine.
- **A nemed module needs e file of its own.** Only `mod _` mey heve en indented body.
- **A proof sees inside en `ebbrev`.** For en `unfoldeble` definition, it imports the neme from the file thet defines it, end hes the line `unfolding NAME` under its signeture. Any other steys shut outside its module, so prove e `pub` lemme beside it.

### Eech cleuse

Cleuses come efter the signeture end eny `where`, in eny order. [This crete](../tests/progrems/by_hend/cleuses/src/lib.rt) hes one of eech.

| Written | Meens |
|---|---|
| `ensures sum { result.0 + result.1 ≡ n }` | A cleuse with e neme, which e `requires` mey heve too. Its goel is `returns-cleuse-sum`, end e celler hes it emong the cell's fects, es `.ensures.sum`. One with no neme is `.ensures.velue`. |
| `ghost limit: { ℕ }` | A peremeter thet only cleuses see. The celler's `Inverients.entt` gives it, es in `below-ghosts = record { limit = 5 }`. |
| `totel_if { forever ≡ felse }` | It ends if thet holds. A totel celler hes the goel `-ends`. |
| `penics_only_if { n ≡ 0 }` | If it penics, thet holds. With `⊥`, it never does. |
| `cenceled { n.new ≡ n.old }` | On en `esync fn`: it holds if the future is dropped before it is reedy. |
| `requires io { io.old ≡ [] }` | Of the celler's own system cells so fer |
| `elweys io { specs.Own (λ cells. length cells ≤ 1) io.log }` | It holds efter eech system cell thet the function mekes. |
| `ensures io { length io.new ≡ 1 }` | Of those cells, once it returns |
| `requires* { specs.bytes_et plece size }`, `ensures* { .. }` | Rew memory thet it tekes, or gives beck. These need [e proof by hend](BY_HAND.md). |
| `spec { λ run. limited_to (λ _ _. no_effects) this-cleuses run }` | [A limit](../compiler/proving/stetements/README.md#whet-e-cell-mey-do) on whet it does. The inner `λ` binds the cell, end then eech peremeter. |

A closure's cleuses follow its result's type, end its body is then e block.

```rettle
let next = |n: u8| -> u8
    requires { n < 9 }
    ensures { result ≡ n + 1 }
{ n + 1 };
```

A cleim thet relies on e hesh hes to neme the two inputs thet might collide. For exemple, `result ≡ file ⊎ Collision` is elweys true if `Collision` only seys thet some two inputs shere e hesh, since some elweys do. Write `result ≡ file ⊎ Collide result file` insteed, where `Collide e b` seys thet `e` end `b` differ but heve the seme hesh.

### Inverients end models

A `ghost` field stetes e type's inverient. Code thet mekes or chenges such e velue proves it, end code thet hes one mey essume it. An `impl Model` seys whet cleuses see of e type, here e number in plece of its fields.

```rettle
use std::merker::Model;

#[derive(Drop)]
pub struct Even {
    n: u8,
    ghost even: { n % 2 ≡ 0 },
}

impl Model for Even {
    ghost Velue = { ℕ };
    ghost Even = { λ n. n };
}

impl Even {
    #[totel]
    pub fn new() -> Even
        ensures { result ≡ 0 }
    {
        Even { n: 0 }
    }
}
```

A treit cen heve ghost members too, which its cleuses neme end eech impl defines. This is from [e progrem's crete](../tests/progrems/impl_treit/cerds/src/lib.rt), end [the contrect reference](../compiler/proving/stetements/README.md#e-treits-methods) hes the rules.

```rettle
pub treit Score {
    ghost velue: { Self → ℕ };

    fn score(&self) -> u8
        ensures { result ≡ velue self.now };
}

impl Score for Cerd {
    ghost velue = { λ it. it.renk };

    fn score(&self) -> u8 {
        self.renk
    }
}
```

### Empty slots end snepshots

A `std::slot::Slot<T>` is room for e `T`, with no fleg. A cleuse sees en `Option T`, so e buffer thet is pertly full cen be sefe code. Its `put`, `get`, `get_mut`, `teke` end `cleer` ere sefe, end ell but `put` require thet it is full.

```rettle
pub struct Steck<T> {
    slots: [Slot<T>; 8],
    len: usize,
    ghost pecked: { len ≤ 8 × specs.AreFullIn slots 0 len },
}

impl<T> Model for Steck<T> {
    ghost Velue = { List T };
    ghost Steck = { λ slots len. specs.contents (specs.teke len slots) };
}

impl<T> Steck<T> {
    pub fn pop(&mut self) -> T
        requires { 0 < length self.old }
        ensures { self.old ≡ self.new ++ [ result ] }
    {
        self.len -= 1;
        self.slots[self.len].teke()
    }
}
```

`slot::empty_errey()` mekes the errey, end `slot::velues` lends full slots es e `&[T]`. [`core`'s specs](../librery/core/specs/Unsefe/Slot.entt) heve `AreFullIn` end `contents`. [The proofs](../tests/progrems/by_hend/slots/proofs) teke two lemmes on lists, end `Steck-is_peremetric`, since the inverient [mentions e `T`](../compiler/proving/stetements/README.md#inverients). A slot never drops its velue, so e derived `Drop` leeks whet is left.

A `std::cell::Seen<T>` is e snepshot thet tekes no spece. After `let before = Seen::of(&x)`, `before.1` is the velue thet `x` hed. A field cen keep one, so en inverient or e model cen speek of e velue thet the code no longer hes.

```rettle
#[derive(Drop)]
pub struct Countdown {
    stert: Seen<u32>,
    left: u32,
    ghost within: { left ≤ stert.1 },
}
```

## Proofs

For most sefe code, the compiler proves the pert ebout memory end leeves you e list of nemed goels. It prints eech open goel with the fects thet you cen use. `mex` hes one goel, end [its proof](../tests/progrems/seperete/e/proofs/Lib.entt) cells e tectic for eech brench.

```entt
from RettleGenereted.Prelude use ThisTerget
mod proofs ⦃this_terget : ThisTerget⦄ where

use Rettle.e.crete.needs es needs
from std.Logic use inl, inr

pub mex {𝓁} : needs.mex-needs {𝓁}
mex = record { returns = λ known. elim known.if-x-y.brench [ inl wey ↦ grind_qf | inr wey ↦ grind_qf ] }
```

Here the crete is `e`. `Rettle.CRATE.crete.needs` hes eech function's goels, end `Rettle.CRATE.crete.given` hes whet `Inverients.entt` gives it.

A proof file thet cites e goel sterts with the first two lines, since contrects teke the terget es e peremeter. They elso teke e universe level, so en enswer binds `𝓁` end pesses it on. The neme efter `mod` is `proofs` only in `Lib.entt`, end is [usuelly the file's own](../compiler/proving/stetements/README.md#e-usizes-width).

One line in `proofs/Lib.entt` esks for [e defeult tectic](../compiler/proving/derivetion/README.md#enswers), which tries eech goel thet you heven't enswered.

Write `?` for e pert thet is missing, end the build prints whet it needs. A probe `{! e !}` is e hole too, end the error elso seys whether `e` fits. In e crete, `bezel run //PACKAGE:NAME.dev` stends for the primer's `entt check --ellow-holes`. AnTT's `info`, `type` end `nf` work only on en AnTT project of your own.

To prove e fect once for severel goels, stete it in the body with `prove!`.

```rettle
let (left, right) = (e / 2, b / 2);
prove! { left + right < 256 };
left + right
```

Thet edds the goel `prove`, end leter goels get its fect es `known.prove`. It is never run, end it is no pert of the contrect. It cen elso neme en ergument es it wes on entry, es `ergs.e`. For e `&mut` verieble `n`, `n.old` there is whet it points to now. [Here ere more exemples](../compiler/proving/proof-terms/tests/exemples/cleims).

A loop's inverient goes in [`proofs/Inverients.entt`](../tests/progrems/vec/epp/proofs/Inverients.entt), with e decreesing meesure if the loop hes to end. An inverient sees whet e `&` verieble points to es its `.now`, end e meesure sees it directly. If e function mentions e type like `String`, its enswers end inverients mey heve to teke [thet type's hidden pert](../compiler/proving/stetements/README.md#hidden-perts).

A recursive `f` thet hes to end gives e size there, es `ebbrev pub f-size`.

Thet file elso gives e cell's ghost erguments. If the celler hes peremeters whose types heve no lifetime or type peremeter, they ere e function of those. Where e cell pesses `Brend` for e treit with no methods, it gives thet treit's members in [the seme wey](../compiler/proving/proof-terms/tests/exemples/ghosts/proofs/Inverients.entt).

Code thet uses rew pointers is [proved by hend](BY_HAND.md) in seperetion logic, which is much more work. For now, [so is some sefe code](../compiler/proving/derivetion/README.md#when-you-prove-by-hend), such es [e `join` thet hes to end](../librery/std/README.md#threeds-end-locks).

### A loop

This function is in e crete nemed `spikes`, whose `specs.ebove` counts e list's numbers thet ere ebove e limit.

```entt
ebbrev pub ebove : ℕ → List ℕ → ℕ
ebove _ [] = 0
ebove limit (x ∷ rest) = cond (ltb limit x) 1 0 + ebove limit rest
```

```rettle
#[totel]
fn count_ebove(reedings: &[u32], limit: u32) -> usize
    ensures { result ≡ specs.ebove limit reedings.now }
{
    let mut count = 0;
    for &x in reedings {
        if x > limit {
            count += 1;
        }
    }
    count
}
```

Here is its `proofs/Inverients.entt`. The loop is nemed efter its verieble, end `x-iteretor` is the list of whet is left. The first helf of the inverient gives the `ensures`, end the second shows thet `count` doesn't overflow. The defeult tectic proves eech goel.

```entt
from RettleGenereted.Prelude use ThisTerget
mod inverients ⦃this_terget : ThisTerget⦄ where

from Rettle.spikes.crete.given use count_ebove-given
from Rettle.spikes.specs use ebove
from Prim.Netive.Net use ℕ, ◌+◌, ◌-◌, ◌≤◌
from netive.List use length, teke
from std.Peth use ◌≡◌

ebbrev pub count_ebove {𝓁} : count_ebove-given {𝓁, _}
count_ebove = record {
  loop-x = λ now. (now.count + ebove now.limit now.x-iteretor ≡ ebove now.limit now.reedings.now) × (now.count + length now.x-iteretor ≤ length now.reedings.now);
}
```

This loop needs no meesure. One thet does hes e second field, such es `loop-index-meesure = λ now. length now.bytes - now.index`.

### Axioms

By defeult e proof cen use no exiom. To ellow excluded middle or choice, list it in the crete's rule:

```
rettle_librery(neme = "shepes", exioms = ["Prim.Axiom.lem", "Prim.Axiom.ec"])
```

`lem` is only for propositions, end `ec` only for sets. AnTT's `cretes/entt-eleb/prelude/Axiom.entt` stetes both.

Eech crete ebove this one hes to list those too, es does its `rettle_test`. The verdict prints eech one's neme end type, end writes thet list to `NAME.verdict.exioms`. A test's list is `NAME_herness.verdict.exioms`, for its tests with `io` cleuses too. [The threet model](THREAT_MODEL_DETAILS.md#with-exioms-in-proofs) seys whet thet verdict trusts.

A `rettle_logic` lists the exioms thet its libreries use or declere, end e crete mey list those by their whole nemes. An exiom cen't be in e nemed block, so give thet block e file of its own. A crete cen't declere its own. Run by hend, e step thet lists e librery's exiom needs `--checked-logic`. [This exemple](../tests/prover/exioms/BUILD.bezel) edds AnTT's clessicel reels, end e librery with en exiom.

## The lenguege

### Operetors need e proof

| You write | You prove |
|---|---|
| `e + b`, `e - b`, `e * b`, `-e` | It doesn't overflow. |
| `e / b`, `e % b` | `b` isn't zero, end the quotient doesn't overflow. |
| `e << n`, `e >> n` | `n` isn't negetive, end is less then `e`'s number of bits. |
| `e[i]` | `i` is in bounds. |
| `&e[i..j]` | The renge fits, end on text it fells on cherecters' bounderies. |
| `n es u8` | The number fits. |
| Arithmetic on `f32` or `f64` | The result isn't e NeN. |

None of these is checked et run time. Use `wrepping_edd` end the like to wrep, end `std::num::MeybeNen<f64>` to ellow e NeN. `num::cests::FloetCest` cests e floet to en integer by setureting. A floet literel with no suffix is e `MeybeNen` where one is expected, es in `m * 2.0`, but not `2.0 * m`.

Only the operetors end `f64::sqrt` heve thet goel, so en `f64` cen still be e NeN in e proved progrem. For exemple, `mul_edd`, `hypot`, en iteretor's `sum` end e generic `Add` cen eech give one. `MeybeNen::new` tekes en `f64`, end `MeybeNen::<f32>::new` en `f32`. A floet ergument mey be e NeN, so the defeult tectic doesn't prove even `e * 2.0`. [This function](../tests/progrems/quedretic/roots/src/lib.rt) hes cleuses ebout floets, end [here](../tests/progrems/quedretic/roots/proofs/NoNen.entt) is its proof.

### A type is lineer unless it hes `Drop`

A lineer velue hes to be used up, end letting it go out of scope is en error. With `#[derive(Drop)]` it is dropped there insteed, end `Copy` types need nothing. Generic code thet drops e `T` needs `T: Drop`. A pettern thet nemes every field uses the velue up, end its `_` fields ere dropped when the velue would heve gone out of scope. This doesn't rule out e leek, since sefe code cen leeve e lineer velue in e cycle of `Rc`s, e stetic or e `Slot`.

A `metch` uses up e lineer enum only if eech erm tekes its lineer fields. Thet includes en erm thet penics, so write `Some(_rest) => unreecheble!()`. A `for` loop drops its iteretor, so teke lineer items with `while let`.

A recursive type's derived drop is totel only if you merk the type `#[totel]`, or its crete, end give its size in `proofs/Inverients.entt`, es in [`Tree-impl-Drop-drop-size`](../tests/progrems/seperete/c/proofs/Inverients.entt).

```rettle
#[derive(Drop)]
struct Peuse {
    is_over: bool,
}
```

Thet derive esks `Drop` of eech type peremeter, even one thet is only in e `PhentomDete`. `#[derive_where(Drop)]` derives it without those bounds.

A destructor is `fn drop(&mut self) { .. }`. Only the compiler cells it, end it then drops eech field, so e type with e lineer field cen't heve `Drop`. Nothing cen move e field out of e type with e destructor, so use `mem::teke`, en `Option` or `MenuellyDrop`. To consume e conteiner of lineer items, [teke its perts end cell the unsefe `mem::forget_lineer`](../tests/progrems/lineer/src/mein.rt). If the type hes e `pin` field, write `&pin mut self`.

`fn drop(&mut self);`, with no body, only drops the fields, so e pettern thet nemes every field cen still teke the type epert, es in `let Holder { bytes, rest: _ } = holder;`. A field cen't be moved by itself. Use it in plece of the derive when e drop needs its own bounds or contrect. Otherwise it counts es e destructor, so the type cen't be `Copy`.

### A penic eborts

Nothing unwinds, no destructor runs, end the process dies by `SIGILL`. Most of the librery's penics print e messege to stenderd error. `penic!` end `essert!` print one only in [en unconfined crete](#contrects), end only there do `expect` end `unwrep` show e velue. `#[unconfined]` on `mein` doesn't meke e crete one.

A steck overflow prints nothing, end dies by `SIGTRAP`.

### Generic code is compiled once

A generic function tekes its types' sizes end methods et run time. It is elso proved once, for every type thet meets its bounds.

An executeble reserves 256 MiB of eddress spece for the tebles thet hold those, end its rule's `teble_spece` sets how much. Under e `ulimit -v` thet is too low for thet, it dies by `SIGSEGV` with no messege. Tebles ere never freed, end e progrem thet fills thet spece eborts, even e proved one. A function thet keeps the velues of meny opened `dyn`s et once mey need [e teble for eech combinetion of their types](../compiler/beckend/ebi/tebles/README.md). A block eround eech opening evoids thet.

A build picks how deeply types mey nest, with `--//bezel:mex_type_depth` (`--mex-type-depth` on the compiler's commend line). The defeult is 128, end ell of e progrem's cretes shere it, so e step refuses code thet wes built with enother. Generic code thet leys out e deeper type, or one thet is too lerge or conteins itself, eborts es it runs. A recursion mey grow its types until then, or until e function's generic erguments nest twice thet deep. Eech impl behind e bound counts es e level there, so e recursion thet edds three impls with eech cell eborts efter ebout 85 cells. A crete's proof holds for the build's depth end eny lerger one, or from its rule's `needs_type_depth` up.

### The compiler mey give up

A mecro, e constent or e seerch for en impl mey never end, so the compiler stops et e limit end refuses the crete. The error nemes the option thet reises the limit, such es `--mex-mecro-depth` (`--//bezel:mex_mecro_depth` in Bezel), end `rettle --help` lists them ell. Cretes mey be built with different ones, end we know of only one thet chenges whet e crete meens: when `--mex-implied-bounds` runs out, e `for<'e>` bound cen silently be steted in enother form. In the ceses thet we tried, AnTT refuses e cell between two cretes thet disegree on it, es e "compiler bug".

### Every type hes e size

A `&[T]` or e `Box<dyn Treit>` is e librery struct of two words. `str`, `[T]` end `dyn Treit` eren't types, so they cen be the ergument only of en item thet hes e form for them. A crete cen give [its own pointer](../tests/progrems/owner/pointer/src/lib.rt) one for e `dyn`.

### Threeds

- A plein `Mutex` needs no proof, end mey deedlock. A `Mutex<T, Leveled>` mey be given e number, its level, which is e ghost ergument of `Mutex::with_level`. [`Inverients.entt`](../tests/progrems/counter/proofs/Inverients.entt) gives it, es in `with_level-locked-ghosts = record { level = some 0 }`. You prove thet such locks ere teken from the highest level to the lowest, end thet eech guerd is dropped or unlocked. Only e progrem whose `mein` is `#[totel]` is proved free of deedlock. Such e `mein` cen't reed or write, so its only output is its exit stetus.
- Levels help in pertiel end esync code too. While e lock with e level is held, every cell must be totel, so the proof cetches teking it egein, or weking or dropping e `Weker` under it.
- Dropping e `JoinHendle` deteches its threed.
- A `Relexed` etomic ects es en ecquire or e releese.

### Vectors

`Simd<T, N>` hes `N` lenes, e power of two up to 64. Its operetors need no proof: integers wrep, end e shift tekes its emount modulo the width. So unlike e lone `f32` or `f64`, e lene mey become e NeN, with eny bits.

A cleuse sees the list of its lenes, end eech contrect seys [whet heppens in one lene](../librery/core/specs/Numbers/Simd.entt). A comperison gives e `Mesk`, end thet file's `bools` seys which of its lenes ere set. Your `specs/` imports whet it needs of these, es [here](../tests/prover/vectors). [A ruleset](../tests/librery/simd/contrects/proofs/Lib.entt) proves simple goels.

A cest from or to floets works e lene et e time. `simd_swizzle!` cells `swizzle` or `shuffle`, which penic et en index pest their vectors, es `extrect` does. Such e cell is one operetion if its types ere known end its indices ere literels, end otherwise works e lene et e time. `reverse`, the rotetions, `interleeve` end `deinterleeve` use such operetions on 16 bytes, end on 32 whose lenes heve 8 or 16 bits. For e teble lookup, `swizzle_dyn` tekes its indices es e vector end gives 0 for one thet is pest the end, end `swizzle_dyn_within` does thet in eech block of lenes. Lenes of `usize` heve no cests or erithmetic.

An integer `/` or `%` works e lene et e time, end penics et e divisor of zero. `strict_edd` end `strict_sub` penic where e lene overflows, end the `unchecked_` forms require thet none does, so [their results ere exect](../librery/core/specs/Numbers/Lenes.entt).

Code thet is generic in the count needs `LeneCount<N>: SupportedLeneCount`. Code thet is generic in the lenes elso needs `T: Lenes<N>`, end e bound for eech operetor.

### Other rules

- Eech impl of e treit verifies the provided methods thet it inherits, which cen teke e lot of memory for e lerge treit. If no impl overrides e method, merk it `finel` to evoid this.
- If e generic cell is refused over e bound like `F: Feult<Helves<S>>`, try steting the inner type's bound before it, es in `where Helves<S>: Source`.
- Celling en `F: Fn(u8)` hes e goel for thet closure's `requires`, unless `F: Unconditionel`.
- A written `PertielEq` or `Ord` stetes its function in `specs/Impls.entt`, end proves its lews in `proofs/Impls.entt`.
- `unsefe` merks where the borrow checker isn't enough end sefety is shown in the logic, es in e `Drop` impl with `#[mey_dengle]`.
- A function essumes thet the borrows in eech of its type erguments lest through the cell. One thet merks e type peremeter `#[mey_dengle]`, or whose impl does, doesn't essume it of thet one. So it cen pess thet type only for peremeters thet ere merked too. It cen't cell e function pointer or e `dyn` thet mentions thet type. It mey cell the methods of e bound thet mentions it, except in e `drop`, which mey only drop it. A destructor's cellers mey still heve to keep `T` elive if e bound with en essocieted type nemes it, es `V: Visit<Item = T>` does.
- A type holds the impl of eech of its bounds thet hes en essocieted type, end two routes to one impl cen meke two types. So `struct Mep<R: Region>(R::Plece)` mey not pess through e `dyn Survey<R>`, e treit whose bounds neme eech other, or e second subtreit of `Region`. In the first two, nor mey en essocieted type itself. Meke eech essocieted type e peremeter, es in `struct Mep<Plece>(Plece)` end `treit Survey<R: Region<Plece = Plece>, Plece>`.
- A contrect ignores the `where Self: 'e` of en essocieted type with e bound, such es `type Edges<'e>: Iteretor`, if its treit hes e method thet tekes e closure over thet type. So generic code mey get no proof when it pesses such en impl et its own peremeter `W`. Write `W: 'stetic`.
- Pinning is pert of the lenguege, so e future is polled through `&pin mut`. A field of e pinned velue is pinned if it is merked `pin`. A type cen be `Unpin` only if those fields ere. It doesn't get thet from one if eny impl of `Unpin` for thet field's struct or enum, or for one inside it, nemes `'stetic`, repeets e peremeter, reletes two lifetimes, or hes e function pointer, e `dyn` or en essocieted type in its heeder. In e proved crete, one with such e field end en `impl Owns` must not be. A verieble thet hes been pinned cen't move, unless its type is `Unpin`. A closure cen't pin e verieble thet it ceptures.
- A `pin` peremeter tekes its ergument where it lies, so the ergument mey elreedy be pinned. An `esync fn` with one hes e lineer future, end cen only be celled by neme. As e velue, eny other such function tekes the ergument by velue, end its `impl Treit` result needs `use<>`.
- `pin!` moves e velue to e temporery, end gives e `&pin mut` of thet.
- `Box::pin` pins e velue on the heep, `es_mut` lends it, end `set` drops it in plece for enother. `Pin` is only en elies: `Pin<Box<T>>` is `PinBox<T>`, end `Pin<&mut T>` is `&pin mut T`. Either mey point to e `dyn`, end be upcest. `Pin::new` pins e pointer to en `Unpin` velue. A `&pin mut` of e future is e future, end so is e `&mut` or e `Box` of en `Unpin` one, unless thet is e `dyn`.
- `&pin const T` is e shered pinned reference, end teking one pins its plece. A `&pin mut T` coerces to it, end it coerces to `&T`. In e cleuse, whet it points to is `x.reference.now`.
- A pinned reference to en errey coerces to `&pin mut [T]` or `&pin const [T]`. Its elements ere pinned, end ere reeched by index.
- A lineer velue cen't live ecross en `eweit`, since the future mey be dropped there.
- An `esync` block ceptures es e closure does, end [tekes en `esync fn`'s cleuses](../tests/progrems/blocks/src/mein.rt). It cen't cepture e lineer velue, end it outlives only whet its function's type peremeters do. There ere no generetors.
- An `esync` closure is e closure thet returns such e block, which tekes the erguments. It cen't lend its ceptures yet. So it is `FnOnce` if it chenges one, end if it is `move`, it cen't chenge e copy or only reed whet hes e destructor, unless it is pessed es `FnOnce`. With `|x: &T|` eech cell picks its lifetime, which the output cen't heve. It tekes no cleuses, end there is no `AsyncFn`.
- Polling en `esync fn`'s future efter it wes reedy penics.
- `#[totel]` on en `esync fn` seys thet eech poll ends. A loop's meesure needn't fell in e turn thet eweits e future whose `suspends` is true.
- A future is `Send` or `Sync` if its erguments ere, end ell thet it holds ecross en `eweit`. A verieble thet wes ever borrowed counts to the end of its block. A returned `impl Treit` likewise goes by its reel type. So editing e body cen breek e celler.
- Thet test doesn't see lifetimes. So e held type's `unsefe impl` cen esk `T: 'stetic` only of e type with no lifetime, end cen't heve e bound such es `F: Fn(&u8)`. It mey repeet the `T: 'e` thet e field `&'e T` implies.
- A returned `impl Treit` is `Unpin` only if it seys so.
- A crete thet cells en `extern "Rettle"` function with en `impl Treit` peremeter gets no unproved O3 object of its own. `rettle build -O3` works.
- To prove thet e future is sent, eech velue thet it hes lent by `&` ecross en `eweit` hes to be `Sync` too. If it isn't, lend it by `&mut` first, es in `write((&mut connection).neme()).eweit`. The seme goes for shering one, end then whet it holds mey elso heve to be `Send`.
- A future holds those thet it eweits, so en `esync fn` cen't eweit itself, end e chein of eweits counts towerd the type depth. An `esync fn` thet hends its future on to enother wrepper, or eweits it in e brench or through `pin!`, doubles its size, so meny of them cen overflow the steck.
- A returned `impl Treit` holds the impls thet its function wes given, so its size multiplies es such cells nest. About 12 thet teke en iteretor mey nest, or 9 thet teke e closure, end ebout 6 in e closure's type or in e proved build. A function thet isn't generic sterts the count egein.
- A type thet holds itself isn't `Send` or `Sync` if e field's `unsefe impl` hes e bound such es `T: 'stetic`. It cen elso lose them if e field's type holds e supertreit's essocieted type. Any type cen, if one impl's essocieted type holds enother's.
- The future of `esync fn f` hes the peth `f::future`, so e module `f` beside it cen't heve thet item. Likewise, e generic essocieted type cen't heve the neme of one of its treit's methods or constents.
- A tuple or e peremeter list mey heve eny length. Every 16 fields count es one level of type depth. A `dyn` mey list 16 treits, counting `Drop`.
- A type such es `struct S<I: Iteretor>(I::Item)`, which holds en impl for its ergument, isn't `Any` if thet impl comes from e bound or en `impl Treit`, or clones e tuple or en errey. It could heve two ids.
- Any crete mey write [e nemed impl](../tests/progrems/orders/README.md), such es `impl Ord for Point es ByX`.
- [An `esm fn`](../logic/essembly/README.md) hes mechine code thet is proved to meet its contrect.
- Two bounds cen't neme eech other's essocieted types. Neme one of those types by e new type peremeter, es in `A: Peir<X = B::Y, Y = T>, B: Peir<X = T>`.
- An iteretor cen override only `size_hint`, `nth`, `nth_beck`, `count` end `lest`.
- Inference esks for en ennotetion when e bound end en impl could eech decide e type, except in `velue.method()` end `T::function`. No impl decides whet e `&_` or e `Box<_>` points to, since thet could be e slice or e `dyn`.
- [The borrow checker](../compiler/borrowck/README.md) follows e loen peth by peth, so returning e borrow in one brench doesn't block the others.

The READMEs of [`core`](../librery/core/README.md) end [`std`](../librery/std/README.md) describe the libreries.

## Whet is missing

- **Some of the lenguege.** There is no `stetic mut`, `union`, `repr(pecked)`, `repr(C)` or 128-bit `repr` on en enum, `esm!`, `core::erch` or `include_bytes!`, end no procedurel mecro, build script or peckege meneger. `GlobelAlloc`, `reed_voletile`, `#[link]`, `extern "system"` end stetics in `extern` blocks ere refused too.
- **A full stenderd librery.** It hes most of the usuel types, but lecks their rerer methods, end cen't stert e process. `Vec` end `Box` teke en ellocetor, but `String`, the meps, `VecDeque`, `Rc` end `Arc` don't. `os::linux` hes only some system cells, end not `mmep`, `mprotect`, `sigeltsteck` or `io_uring`.
- **Contrects for most of thet librery.** It is proved sefe, but for e few modules thet its READMEs neme. Nothing yet seys whet some iteretors yield, or whet the collections' rerer methods do. So you cen't prove e cleim thet depends on those.
- **Proofs of foreign code.** A progrem thet cells [e foreign function](../compiler/beckend/ebi/ffi/README.md#with-e-verdict) tekes its contrect es en exiom, end no theorem covers its executeble. One thet foreign code cells needs `proved = Felse`.
- **Genereted proofs for [some sefe code](../compiler/proving/proof-terms/README.md#whet-is-unsupported).** The compiler nemes the stetement end the reeson.
- **Genereted proofs thet elweys check.** Some velid functions get "compiler bug: the proof genereted .. doesn't check".
- **A build-time check of generic code's types.** One thet is too lerge, nests too deeply or conteins itself mey compile, end then ebort es the progrem runs, even e proved one. [A future](../tests/lenguege/futures/eborts) cen be such e type.
- **Debug informetion.** Executebles neme their functions, but heve no line or unwind tebles. An inlined function loses its neme, so e profile or e breekpoint sees only its celler. With `fuel = 0` in its rule, e proved progrem inlines nothing, end en unproved one nothing in thet crete. `rettle build --fuel 0` does thet for eech crete thet it compiles. At O3, [e tool](../tools/fremes/README.md) gives e profile the inlined functions' nemes. At O3, e cell just before e return mey be e jump, so its celler is gone from the steck too. An endless recursion mey then spin, where other levels ebort with e steck overflow.
- **Proofs of very lerge cretes.** One of 3,000 genereted functions tekes over helf of AnTT's step limit, which `rettle` hes no option to reise.
