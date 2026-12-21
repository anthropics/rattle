# AnTT's primer, the fine print of §6: pitfalls, with the measurements

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
What `simp` does at native numerals is in `primer-tactics.md`.
`rg -n '^#' docs/primer-pitfalls.md` lists what is here.
AnTT's tests (`crates/antt/tests/primer.rs`) check the errors named.

## 6. Pitfalls

### 6.1 A λ or a tuple needs its type: `ExpectedFunctionType`, `ExpectedRecord`

- **A λ or a tuple needs its type from somewhere in the application around it.**
  As an argument it usually has it.
  The expected type of the whole application is consulted before it: `Π_prop (λ a. …)` against a known goal is fine.
  And a check that still lacks its type waits until the rest of the clause's right side has been read: `(a, b) ∈ s` and `ap (λ r. r.0) e` are fine too.
  Where nothing in the application decides the type you get `ExpectedFunctionType` or `ExpectedRecord`, at the term that lacks it.
  Give the head's implicit by name, as the message says, or move the literal into a `where` helper or a typed `let`.
  A λ whose binder is a tuple pattern may get `unsolved` instead. At the head of an application, or under an untyped `let`, the error is `CannotInfer`.
  Annotating a λ's binder, `λ (x : T). …`, helps where the message offers it (a tuple pattern or a projection of `x` that needs `T`), not where the λ itself has no function type to meet.
  It helps too where the λ heads an application or stands under an untyped `let`.
- **A constructor that is short of arguments is a plain function**: its parameters, its left-out arguments and a `_` among the written ones cannot name the missing ones.
  With `w : ℕ → W n`, `w` is no `(x : ℕ) → W x`: write `λ x. w x`.
  So too where only the result tells an omitted argument on which a field's type hangs: for `v : {b : Ty} (x : El b) → Val b x` at `(x : ℕ) → Val t x` write `λ x. v x`.
- **A section says only that it is a function**, if it leaves a parameter or an implicit out and its type is still open: write the type.
- **Write the family** of a function that goes to a dependent combinator, if it stays unsolved: `cong (inj {A = A} i) p`, with `inj i : A i → Sig A`.
- **Proofs of `⊥` and of `¬ A` are all equal, so they tell nothing.** An argument that shows only inside such a proof stays unsolved (`n` in `T (h n)`, with `h : ℕ → ⊥`): write it.
  So does a proof that an `abbrev` hands to `omega` or `grind`, which may use it only to refute a case: write `h` in `l n f h e`.
  Write it in a tactic's list too: left out there, it is read off as written, or the tactic chooses it.
  Two hypotheses or instances whose types differ in such proofs alone have one type: name the one that you mean, in a tactic's call too, which goes on if a look-up fails.
  But for `hlevel` and `assumption`, a tactic's call still goes by how such a proof is written, and may refuse a goal that is typed only by this rule.
  State the equation at the proof that the goal shows (`let e' : f k ≡ n = e`), for `rw e'`, `simp e'` or a bare `cc`; `cc e'` refuses it.
  In a recursive call write such an argument out if it changes: left out, it counts as unchanged, and the function may then compute otherwise than a twin that writes it.

### 6.2 "stopped at the step limit": `ResourceLimit`, `--step-limit N`, slow checks

- **"Stopped at the step limit".**
  Every declaration's elaboration and kernel check run under a deterministic limit, fifty million steps by default.
  The refusal says which text was being elaborated, where the steps went, and often the two types being compared.
  Where it was the kernel's check that met the limit, the first words say so, and any figures come from a second elaboration.
  Look at the two types that it shows, and at where it says they differ: two large numbers are compared by counting.
  It may also quote two calls that AnTT "had gone on to compute": many steps went there, so read them first.
  If the two should not be equal, the mistake is often right there.
  If they should be, prove that by a lemma and rewrite with it: AnTT was about to compute both.
  If they hold a `?N`, write that blank first.
  Where the steps went into compiling and confirming clauses, there are three usual causes.
  The match is genuinely large, and `--step-limit N` is the remedy (the first run under another limit checks again all that is imported).
  Or an index of a type it matches on holds a computation.
  So may a hypothesis on that index with a large unary number, `h : r ≡ n + 1000 * 1000` before `Vec n`: state it after the matched argument.
  Or a right-hand side is costly to confirm: AnTT reads it twice, and the kernel checks it in the compiled function and again in the clause's equation.
  Then move that right-hand side, or its costly part, into a top-level definition that matches on nothing.
  That top-level definition has only variables on its left.
  Hand that top-level definition the clause's variables (`docs/slow-checks/2-clauses.md`).
  Where AnTT compares two terms that begin with different definitions, AnTT unfolds first the definition whose module stands higher in the import graph.
  If the two definitions are in one module, AnTT unfolds the later definition first.
  The definition that AnTT unfolds first may be the costly one (`docs/slow-checks/5-order.md`).
  As a rule that does not depend on how you run AnTT: a file checked alone and `antt check DIR` take the same steps.
  What else it can be, how to see which, and what to do about a check that is merely slow: `docs/slow-checks.md`.

### 6.3 and 6.4 Arithmetic: `omega`; no `linarith`, `ring`, `decide`; the laws of ℕ; native numbers

- **Linear arithmetic over the native numbers is `omega`** (`primer.md` §6.3).
  AnTT has no tactic `linarith`, `ring` or `decide`.
  For an order or an equation with variables that `omega` does not prove, try `grind`; then lemmas, either by hand or with tactics (§4.9, §4.10).
  The tactics for proving an order or an equation with variables from lemmas are `rw`, `simp`, `search`, `grw`, `cc` and `grind`.
  The tactic `grw` is for `≤`.
