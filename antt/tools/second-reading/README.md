# A second reading

What a text means must not turn on how AnTT happens to read it.
`run.py` reads each text twice, the second time with some of those accidents turned the other way, and asks the kernel whether the two readings convert.

```
cargo build --release -p antt --config tools/cfg/second-reading.toml &&
  python3 tools/second-reading/run.py "${CARGO_TARGET_DIR:-target}/release/antt" /tmp/second-reading lib lib/native-text port/cubical port/seplogic
```

The whole gate runs the controls alone. A nightly job that is not in this tree runs the rest.

## The flips

| flip | what is turned |
|---|---|
| `nodes`, `nodes=N` | each arena of surface terms begins with some idle nodes, so the numbers of nodes move |
| `share` | no definition shares a node with another |
| `fresh` | each task begins on an evaluator that has loaded and kept nothing; `fresh.sh` holds the cache's files to those of a run without it |
| `cases` | the cases of a match are read from the last constructor to the first (not at a type with a path constructor, in an `elim` with a motive, or at the root of a `mutual` block) |
| `faces` | where a text is read once for each side of `φ ∨ ψ`, the last side comes first |
| `waits` | what solutions have woken is taken up from the other end |
| `leave` | no comparison is left to the kernel |
| `alone` | a function's signature is read once more with no body in sight (not in a `mutual` block, nor with an `unfold … in`) |
| `lists` | a tactic's list is reversed, where it is the call's first argument. This is a control: the order is part of the text, so what moves is counted and is no fault |

`--twin` turns no switch: it writes out the blanks that `antt info` can write, and keeps an edit even if it moves an item.
A function or a `mutual` block that is refused under the flips is read again without them, so that it hides nothing that rests on it.
