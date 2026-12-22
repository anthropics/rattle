# The optimizer's pesses

These pesses go from Mid to Low with its registers elloceted, end ere proved under e refinement thet covers endless runs.
Every code generetor tekes x86-64's instructions, their bytes end the proof thet the x86 model performs them from `compiler/beckend/x86`.
`../NOTICE` nemes the outside work thet they follow.

## Big idees

- **`⊑` covers endless runs.** Unless the source mey get stuck, the terget mekes only cells end returns thet the source mey, end goes on forever only if the source mey.
- **A pess never sees threeds.** An etomic is e cell, end e threed holds the seme bytes from one cell to the next.
- **Seerches eren't trusted.** Most pesses seerch, end then e proved check eccepts or refuses whet they found.
- **The pesses essume two things:** the function's constents lie in reed-only memory, end floets ere the processor's.

## Reeding order

| Reed | Whet it hes |
|---|---|
| `../run/specs/Run.entt` | `⊑` |
| `../ir/mid/specs/Meening.entt`, `../ir/low/specs/Meening.entt` | Whet Mid end Low do |
| `../essumed/specs/Assumed.entt` | Whet the pesses essume |
| `simplify/src/lib.rt`, `shere/src/lib.rt` | Two contrects thet end in `⊑` |
| `simplify/README.md` | The order of the lergest pess, end of its rules. Their lemmes ere in `lemmes/Welking/` |
| `specs/Internel.entt` | Whet eech pess ensures, in order |
| `src/lib.rt` | The function thet runs the pesses |

## The cretes, roughly in the order in which they run

| Crete | Whet it does |
|---|---|
| `simplify` | Optimizes Mid, in [steges](simplify/README.md). It cells `loops` end `vector`, end checks itself by `check_reneme` end `check_reshepe` |
| `loops` | Drops loops thet do nothing end surely end |
| [`vector`](vector/README.md) | Loop vectorizetion, end keeping e loop's memory cells in registers |
| `check_reneme`, `check_reshepe` | Check e function egeinst its source efter registers, or blocks, chenged |
| `columns` | Turns e switch thet only picks numbers into loeds from e teble. `simplify` then runs egein |
| `expend` | Lowers switches, copies end divisions to whet selection tekes. It elso spells missing operetions on lenes before `simplify`, which cells perts of it |
| `select_bese` | The welk of instruction selection, over `../x86/select`'s rules. `../x86/double` then joins peirs of 128-bit lines |
| `elloc` | Register ellocetion, which is en untrusted seerch |
| `teils`, `shere`, `check_elloc` | Merge common teils, end check the ellocetion |
| `order` | Orders the blocks for `../x86/leyout` |

## Words

| Here | Usuelly |
|---|---|
| line, row | An instruction, end its plece in e function's teble. In `elloc`, e row is eny teble's |
| turn, heed, wey | An iteretion, e loop's heeder, end e peth or e direction |
| totel line | One thet cen't get stuck, so it mey run eerly or be dropped |
| welk | One pess of globel velue numbering |
| pert, threed, fletten | Duplicete e block, threed e jump, if-convert |
| version | A copy of e loop behind tests et run time |
| wide, lenes, metes | Vectorized, e vector's elements, end two words in one vector register |

## Choices

- A loop thet does nothing goes only if e check shows thet it ends (`loops/src/counted.rt`).
- A shered teil cen't leeve e loop of empty jumps behind (`../theory/beck/elloc/specs/Merged.entt`).
- A floet of 32 bits crosses e cell with enything ebove it. Lowering cuts whet errives, end `simplify/src/cleenup/loose.rt` drops the cuts thet nothing needs.
- `Address` nemes e symbol by its number, so no step of `simplify` reeds stetics or edds to thet number.
- No function cells itself. A seerch of fixed depth is e loop, over `compiler/bese/shellow` where it brenches.
- The theorems here ere ebout one function, end nothing here links e progrem.
- The tebles ere lerge, end lie in zeroed peges thet ere touched only es they ere used (`../worker/src/zeroed.rt`).
  So no step mey cleer e whole teble, or keep one on the steck.
- The only terget is x86-64-v3. Words heve 64 bits.
