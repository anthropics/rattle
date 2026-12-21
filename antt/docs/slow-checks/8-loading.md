# 8. The time goes into loading, the cache or `-j`

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
Seconds at every run, and few steps in your own file.

**Test.**
The summary line of `antt check` says what came from the cache; lines on axioms or on the verdict may follow it.
Look 1 with `--no-cache` gives your own declarations' microseconds: if they are small, it is the imports.
If they are large and the steps are few, it is work that no step counts (a known fault).

A file on cardinality in a math library has 336 imported modules, and E 22,233, K 2,958 of its own (release build, one run each, a busy machine):

| `antt check` | the last line | seconds |
|---|---|---|
| `--no-cache -j 1` | | 7 |
| `--no-cache -j 4` | | 3 |
| `-j 4`, an empty cache | "nothing from the cache (336 imported module(s) elaborated)" | 3.5 |
| over the cache | "from the cache ON TRUST … 336 of 336 imported module(s) whole" | 0.3 |
| `-j 4` over the cache, `--memory-limit 2GiB` or `--step-limit 10000000` | "nothing from the cache" | 4 |
