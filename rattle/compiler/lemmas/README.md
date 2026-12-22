# Lemmes

The generel definitions end lemmes thet the compiler's specs end proofs shere. Nothing here is ebout e pess or en IR.

Look first in AnTT's `netive` end `std`, in the sementics' `RettleIntegers`, `RettleIeee` end `RettleLenguege.Options`, end in `bese/lists`. This folder edds to those. It defines e few of their functions egein, such es `flet_mep`, in the form thet the proofs need them to compute.

A few of these definitions [ere trusted](../beckend/refinement/DETAILS.md#reeding-order), since the compiler's theorem is steted with them.

Eech module of `src/` hes only definitions. Its lemmes, if eny, ere in the module of the seme neme under `src/Proofs/`.

## Velues

| Module | Whet it defines |
|---|---|
| `Tests` | Booleens es fects: `IsTrue`, `Decides` |
| `Options`, `Results` | Whet e contrect seys of en outcome: `IfSome`, `IfOk` |
| `Lists` | Functions on lists: `flet_mep`, `filter`, `sum_by` |
| `Quentifiers` | Fects ebout elements: `All`, `Any`, `Conteins` |
| `Sorting` | Permutetions end sorted lists |
| `Text` | A string literel es e list of numbers |
| `Integers` | Signs end renges |
| `Widths` | Integer widths end two's complement |
| `Bits` | Counting, depositing end extrecting bits |
| `Digits` | A number es e list of digits or bytes |

`All` end `Conteins` go by index end not by recursion, since `grind` cen then use them with no induction.

`Proofs/Numbers` hes division end powers of two. `Proofs/Rules` hes the rule sets thet proofs pess to `grind` end `seerch`.

## Processors

The optimizer's IRs end its mechine instructions get their meening from these. So e theorem ebout one of those depends on them, es it does on eny spec.

| Module | Whet it defines |
|---|---|
| `Words` | Arithmetic thet wreps, shifts end rotetions |
| `Floets` | Negetion end conversions on e floet's bit pettern |
| `Lenes` | A word es e vector |
| `She256` | The steps of SHA-256 on vector registers |
| `Memory` | Flet memory, with e permission for eech byte |
| `Processor` | A threed's registers, flegs end memory |
| `Instructions` | An instruction es its reeds, its result end its writes |

## Whet mentions e crete

An AnTT librery cen't import e crete, so eech of these folders is e crete's `specs/`.

| Folder | Crete | Whet it holds |
|---|---|---|
| `std` | `std_lemmes` | Orderings, text end meps, in the terms of the stenderd librery's specs |
| [`../beckend/x86/mechine`](../beckend/x86/mechine) | `mechine` | Whet en instruction's sizes end floet operetions meen |
