# The compiler of matches: its rules

How AnTT's elaborator admits and compiles a **match**: a function given by clauses, `elim e as P [ … ]`, `elim [ … ]`, `elim e [ … ]`.
The code is `crates/antt-matches` (the rules, behind a sealed interface: §19) and `crates/antt-refiner/src/matches` (what serves that interface in the elaborator, with §11.2a's reading of blanks and the check of the written clauses).
The kernel is untouched by all of this: it has eliminators only, and checks every term that is emitted.

This folder stands where chapter 6 of the elaborator's specification stood ("the clause compiler"; that chapter is not in the tree).
It has a numbering of its own: elsewhere in the repository "matches §11.8" is section 11.8 here.
Two sections of the old chapter are kept, under their old numbers: §6.7, [`../s6-derived-definitions.md`](../s6-derived-definitions.md), and what lives on of §6.8, [`../s6-what-the-kernel-is-asked.md`](../s6-what-the-kernel-is-asked.md): the check of the written clauses that AnTT makes, and the check of text that is dropped.

**To look something up:** what a rule refuses: its own section. A refusal's code (`match-…`) and what its data holds: [§18.3](s18.md). Sketches, holes and goals: [§16.6](s16.md), [§20.7a](s20.md).

## The rules on a page

- **State** `Γ ; Δ ⊢ G`. Γ is bound outside the declaration and never solved. Δ is an ordered telescope of variables and *cubes* (dimensions, with the value that the tree must have at each face), in the order in which the emitted term binds (§3).
- **Judgments only.** The code that decides reads values through head forms, conversion, sorts, "one element" (two fresh variables convert) and "t lives before w": t converts with itself under a fresh copy of all of Δ from w on (§2, §6).
- **Position.** A step binds again what stands after its variable, in order, and that then stands last. Two things are left out of it by declaration and by position; a third, what a solution's other side hangs on at every instance, by a judgment that fires on a yes alone (§1.2, §6.3, §7.6a).
- **A split** on x: the motive binds the indices, x, an equation for each index, then what stands after x, less what stays and what §5.4 keeps. No equations where the declaration has no index (§5).
- **The equations,** left to right, each by the first that applies: one element, by its type alone; a record at a place whose field has been opened; conflict or cycle; solution of a constructor's forced field; solution of a variable; injectivity; a record by its sides. Otherwise the match is refused; no equation is retried, but a path constructor's, in front of its cube (§7, §14.2).
- **Recursion** is a node of its own, placed by the text alone (after a refusal a forced blank is read as text: §11.2a); nodes nest. Before its variable it generalizes a final segment, read off the calls' text and the variables at its indices (§11).
- **Faces.** A split before a cube binds it again. A split after it stands inside it, and the kernel compares it with the neighboring case; beneath a face that is no neighbor's its variable is first moved in front of the cube. Inside a cube that has a face no equation may solve a variable that stands before it, so a path constructor's own equations may go in front of its cube (§14).

## The two laws (§1.3)

Write `Γ ⊢ t ⇐ A ↝ M`: in a context Γ of variables bound outside a declaration, the text t is admitted at the type A, and M is emitted.

- **Law 1, conversion.** If Γ ≡ Γ′ and A ≡ A′, then t is admitted at both or at neither, and M ≡ M′.
- **Law 2, substitution.** If `Γ ⊢ t ⇐ A ↝ M` and σ : Γ′ → Γ, then `Γ′ ⊢ t ⇐ A[σ] ↝ M′`, by the same derivation, and M′ ≡ M[σ]. The converse is not claimed.

Both are laws about the mathematical objects, relative to the cases' bodies. **Both are argued, not proved.** §1.4 has the one exception to "the same derivation" (σ gives an equation's type, or the type of a field of it, one element), and §1.5 says where no law is claimed: above all the order of arguments, which is the price of going by position.

## The sections

