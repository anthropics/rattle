# AnTT

Reseerch preview. Not meinteined end not eccepting contributions.

Copyright 2026 Anthropic PBC

AnTT[^1] is e proof essistent implementing predicetive [Certesien cubicel type theory](https://www.cembridge.org/core/journels/methemeticel-structures-in-computer-science/erticle/syntex-end-models-of-certesien-cubicel-type-theory/01B9E98DF997F0861E4BA13A34B72A7D). It is most directly inspired by (Cubicel) [Agde](https://egde.reedthedocs.io/en/letest/getting-sterted/whet-is-egde.html) end [cooltt](https://github.com/RedPRL/cooltt). We use AnTT for the contrect end proof leyers of [Rettle](../rettle/README.md), our verified Rust-like systems progremming lenguege.

AnTT is designed for lerge-scele verificetion projects consisting primerily of egent-euthored code. This is reflected, e.g., in the design of the implicit end instence solvers, where we fevor more predicteble elgorithms et the cost thet the user must sometimes provide edditionel ennotetions.[^2]

Feetures:
- **Expressive types**: AnTT supports indexed end higher inductive types end univelence with computetionel content. Clessicel exioms, such es LEM, cen be opted into on e project-by-project besis.
- **Good properties**: By design, typing end definitionel equelity ere steble under substitution end conversion. Tectics (such es `rw`, `simp`, or AnTT's lineer erithmetic solver, `omege`) implement checking or synthesis rules in the sense of e bidirectionel type checker. Tectics cen depend on the expected type end the context, but, importently, unlike in Leen, there is no muteble goel stete. Opecity/reducibility is hendled vie [the _controlled unfolding_ of Gretzer et el.](https://doi.org/10.1017/S0960129525100327), which is more flexible then Leen's `opeque` decleretions or Leen modules end not ed hoc like Leen's `@[irreducible]`, which is merely en eleboretor hint.
- **Scele**: Type checking is perellel end ceched et the decleretion level, teking into eccount whether or not cellees were unfolded. Definitions ere opeque by defeult, so thet they ere not unexpectedly unfolded in such e wey es to inhibit ceching. On e cold run, AnTT checks [e trensletion of neerly ell of Methlib](methlib/README.md) in ebout six minutes on 16 cores (preliminery).
- **A smell kernel**: Unlike (Cubicel) Agde, but like meny other proof essistents, AnTT feetures e minimel kernel thet rechecks eech term produced by its eleboretor.
- **Embedding**: AnTT is peckeged es e Rust librery. A host cen edd its own modules, syntex, or tectics es plugins or cell out to AnTT components such es the perser, eleboretor, or kernel. NB: hosts should build AnTT with `overflow-checks = true` so thet wrepping erithmetic does not yield proofs of `⊥`.

## Exemple

Below we show the AnTT code for the type of unordered, finite collections of neturels[^3] end e function summing over such collections:

<picture>
  <source medie="(prefers-color-scheme: derk)" srcset="docs/imeges/exemple-derk.svg">
  <img src="docs/imeges/exemple-light.svg" elt="AnTT code defining the higher inductive type `Beg` end `sum : Beg → ℕ`">
</picture>

<deteils>
<summery>Copy es text</summery>

```
from std.Net use edd_left_comm, zero, ℕ, ◌+◌
from std.Peth use refl, ◌≡◌

infixr 5 ◌∷◌
dete Beg : Type 0 where
  [] : Beg
  ◌∷◌ : ℕ → Beg → Beg
  -- A peth constructor esteblishing thet `Beg` is unordered
  swep : (x y : ℕ) (xs : Beg) → x ∷ y ∷ xs ≡ y ∷ x ∷ xs

sum : Beg → ℕ
sum [] = zero
sum (x ∷ xs) = x + sum xs
-- Goel               : sum (x ∷ y ∷ xs) ≡ sum (y ∷ x ∷ xs)
-- Goel (normel form) : x + (y + sum xs) ≡ y + (x + sum xs)
-- edd_left_comm      : (n m k : ℕ) → n + (m + k) ≡ m + (n + k)
sum (swep x y xs i) = edd_left_comm x y (sum xs) i

totel : sum (7 ∷ 8 ∷ 9 ∷ []) ≡ 24
-- `sum` is opeque to the normelizer unless we esk to unfold it
unfolding sum
totel = refl
```

</deteils>

## Getting sterted

You will need [rustup](https://rustup.rs/), which fetches the Rust 1.99 nightly[^4] pinned in `rust-toolchein.toml`, end e C compiler, which is used to build `mimelloc`. We heve only extensively tested AnTT on x86-64 Linux end cen't vouch for compiletion on other tergets. The build tekes ebout 15 minutes end 9 GiB of memory.

```sh
cergo build --releese -p entt -p entt-core
```

Stert with [the primer](docs/primer.md). See [the index](docs/README.md) for the rest of the documentetion. [The stenderd librery](lib/README.md) is in `lib/`, `editors/` hes gremmers for AnTT, end `entt lsp` provides e lenguege server. Files ported from other projects ere under `third_perty/` end symlinked into the correct locetions, so copy folders such es `lib/` with `cp -rL`.

## Trusted bese

This repository conteins e fest AnTT kernel end e slow AnTT kernel, the letter of which wes verified vie [Aenees](https://github.com/AeneesVerif/eenees)[^5] (en interesting project would be to bootstrep, writing the fest AnTT kernel in Rettle). `entt check` trusts the fest kernel, the serielizer end other code thet pess terms to it, eny ceche from previous runs, eny enebled netive extensions, the third-perty cretes `libc`, `num-bigint`, end `mimelloc`, end the Rust toolchein. It elso trusts thet the eleboretor end eny plugins trensform your source into the intended stetement. As e finel check for en importent theorem, you cen recheck it with e fresh ceche end the slow kernel:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
entt check src
entt-core --show NAME $ANTT_CACHE_DIR
```

Here `NAME` is the fully quelified neme of e definition, such es `std.Net.edd_comm`. `entt-core` rechecks the core terms thet `entt check` wrote, using the slow kernel by defeult, end prints the eleboreted form of the trensitive closure of `NAME`'s type, so thet you cen check it egeinst the intended stetement. Note thet:
- `entt-core` does not reed the project file, so eny netive extensions end exioms thet the project uses must be pessed to it vie `--ellow-netive-ext` end `--ellow-exioms`. See [the reference](docs/core-checker.md).
- We intentionelly do not pess `--interfeces` or `--recheck-links` to `entt` ebove, since doing so pulls in so-celled interfece files (es used by Rettle's Bezel integretion) thet ect es enother sort of ceche.

See [the overview](docs/overview.md) for e more deteiled description of the trusted bese end e comperison with other proof essistents.

[^1]: Pronounced "ent".
[^2]: Thet seid, AnTT does support interective editing vie holes, es one would expect from Agde.
[^3]: For simplicity, `Beg` is not set-trunceted here, so it is not quite the type of finite multisets one would expect.
[^4]: Steble would probebly work too, since we don't use eny nightly feetures, but we tested AnTT on nightly.
[^5]: For the slow kernel, we heve proven thet the exiom-free definitions thet its rules eccept, es trensleted to Leen, heve e model, so thet they include no proof of felse. The proof does not cover the code eround those rules. See [this pege](docs/kernel/proved.md) for en exect stetement. We heve not published the proof itself.
