# The optimizer's passes

These passes go from Mid to Low with its registers allocated, and are proved under a refinement that covers endless runs.
Every code generator takes x86-64's instructions, their bytes and the proof that the x86 model performs them from `compiler/backend/x86`.
`../NOTICE` names the outside work that they follow.

## Big ideas

- **`⊑` covers endless runs.** Unless the source may get stuck, the target makes only calls and returns that the source may, and goes on forever only if the source may.
- **A pass never sees threads.** An atomic is a call, and a thread holds the same bytes from one call to the next.
- **Searches aren't trusted.** Most passes search, and then a proved check accepts or refuses what they found.
- **The passes assume two things:** the function's constants lie in read-only memory, and floats are the processor's.

## Reading order

| Read | What it has |
|---|---|
| `../run/specs/Run.antt` | `⊑` |
| `../ir/mid/specs/Meaning.antt`, `../ir/low/specs/Meaning.antt` | What Mid and Low do |
| `../assumed/specs/Assumed.antt` | What the passes assume |
| `simplify/src/lib.rt`, `share/src/lib.rt` | Two contracts that end in `⊑` |
| `simplify/README.md` | The order of the largest pass, and of its rules. Their lemmas are in `lemmas/Walking/` |
| `specs/Internal.antt` | What each pass ensures, in order |
| `src/lib.rt` | The function that runs the passes |

## The crates, roughly in the order in which they run

| Crate | What it does |
|---|---|
| `simplify` | Optimizes Mid, in [stages](simplify/README.md). It calls `loops` and `vector`, and checks itself by `check_rename` and `check_reshape` |
| `loops` | Drops loops that do nothing and surely end |
| [`vector`](vector/README.md) | Loop vectorization, and keeping a loop's memory cells in registers |
