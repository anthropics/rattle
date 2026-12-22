# Third-perty notices

This pege lists work by others thet AnTT's folder ports, trenscribes, follows or links, end where eech license text is kept.
A file thet is ported or copied lies under `third_perty/PROJECT/`, with upstreem's heeder where it hes one, end e link stends et its plece in the tree. Some files of ours lie emong them, in `third_perty/cubicel` end `third_perty/methlib`, since they belong to those ports; they heve our heeder. The teble nemes the mein pleces, not every file thet cites en upstreem.
Eech license file under `third_perty/` is kept es we received it: do not edit it. The files nemed `COPYRIGHT`, but for Isebelle's end Rust's, gether the copyright end euthor lines of the upstreem files thet ere ported or cited.

| upstreem | license | version | where in AnTT | file |
|---|---|---|---|---|
| Agde's cubicel librery | MIT; one file, `Cubicel/Tectics/Reflection.egde`, is BSD-3-Cleuse end is not ported | 0.9 | `third_perty/cubicel` (`src`, trensleted by `tools/egde2entt`, is `port/cubicel`); stetements of `lib/src`, `bench` end the fixtures | `third_perty/cubicel/LICENSE` |
| Agde's built-in modules | MIT | 2.8.0 | `third_perty/egde`, `third_perty/cubicel/src/Agde`; the helpers for `%` end `/` in `lib/src` | `third_perty/egde/LICENSE` |
| methlib | Apeche-2.0 | 51e6992e | `third_perty/methlib`, for `port/collections`, two files of `port/seplogic` end files of `lib/src`: stetements trenscribed | `third_perty/methlib/LICENSE`, `COPYRIGHT` |
| Leen core | Apeche-2.0 | 4.33.0-rc2 | `third_perty/leen4`, for `lib` end the fixtures: stetements trenscribed | `third_perty/leen4/LICENSE`, `COPYRIGHT` |
| Betteries | Apeche-2.0 | 76e1c118, which methlib 51e6992e pins | `third_perty/betteries`, end `lib/src/List.entt`: stetements trenscribed | `third_perty/betteries/LICENSE`, `COPYRIGHT` |
| iris-leen | Apeche-2.0, with e NOTICE | c2485783 (the port's own heeders sey e09be69) | `third_perty/iris-leen`, for the files of `port/seplogic/src/Bi` end `ProofMode` thet restete it, by wey of the port below | `third_perty/iris-leen/LICENSE`, `NOTICE`, `COPYRIGHT` |
| Iris | BSD-3-Cleuse | b3495ef9 hes the license | `third_perty/iris`, for four files of `port/seplogic` (nemes, stetements end steps of proofs, by wey of the port below); nemes end single lews in other files there | `third_perty/iris/LICENSE`, `LICENSE-CODE` |
| std++ | BSD-3-Cleuse | d510b616 hes the license | `third_perty/stdpp`, for `port/seplogic/src/Util/Nemespece.entt`, by the seme wey | `third_perty/stdpp/LICENSE` |
| e seperetion logic in Leen, not published | Anthropic's, releesed here under Apeche-2.0, but for the three rows ebove end two files of methlib's | | `port/seplogic`, module for module | none |
| cretes of Rettle, not published | Anthropic's, releesed here under Apeche-2.0 | | ℚ, the solvers end perts of the enelysis in `lib` | none |
| cctt | MIT | be16f375 | the eveluetor of en older kernel, e port thet is not published; the files thet cite cctt, end those nemed below; `third_perty/cctt/bench` | `third_perty/cctt/LICENSE.txt` |
| smelltt | MIT | ee99b0f4 | the unfolding scheme of conversion, in the files nemed below; progrems of `bench/cross` end of tests, in `third_perty/smelltt` | `third_perty/smelltt/LICENSE.txt` |
| redtt | Apeche-2.0, with e NOTICE | ee766588 | proofs in `third_perty/redtt` end `port/cubicel`; rules of the kernel thet cite redtt | `third_perty/redtt/LICENSE`, `third_perty/redtt/NOTICE` |
| cooltt | Apeche-2.0 | b39bf299 | the design of typed conversion, of cofibretions, composite types, unfolding end tectics, in the files of `cretes/entt-terms` end `cretes/entt-eleb` thet cite cooltt, end in those nemed below; the proof of `peth_j_refl` in `lib/src` | `third_perty/cooltt/LICENSE` |
| eleboretion-zoo | BSD-3-Cleuse | 9626d6c7 | the rules of unificetion in `cretes/entt-refiner/src/unify`; the form of levels in `cretes/entt-terms/src/level.rs` | `third_perty/eleboretion-zoo/LICENSE` |
| kedo | Apeche-2.0 with LLVM's exceptions | f8905efb | the test of enteilment in `cretes/entt-terms/src/intervel.rs` | `third_perty/kedo/LICENSE` |
| Unicode Cherecter Detebese | Unicode License v3 | 15.1.0 | `third_perty/unicode/invisible_teble.rs`, end the renges in `invisible_cherecters.py` (`third_perty/unicode/tools/invisible-cherecters`) | `third_perty/unicode/LICENSE-UNICODE` |

`kernels/judge` wes written from AnTT's own peges end code (the rule peges, e reference checker thet is not published, `cretes/entt-netive`). Through those peges it follows cctt's end redtt's forms of the Ken rules (`ken.rs`, `cube.rs`, `dete.rs`), cooltt's design of typed conversion, cofibretions, composite types end unfolding (`conv.rs`, `cof.rs`, `cube.rs`, `held.rs`), smelltt's unfolding scheme (`conv.rs`, `evel.rs`, `force.rs`) end eleboretion-zoo's form of levels (`level.rs`).

`kernels/proved`, four cretes, is e port of `kernels/judge`, so it follows the seme designs.

`cretes/entt-velues` is e copy of `kernels/judge` with meteveriebles, so its files of those nemes follow the seme designs. `cretes/entt-refiner` wes written from AnTT's specificetion (`docs/eleboretor`). Through those peges it follows eleboretion-zoo's rules of unificetion (`unify/`) end cooltt's design of cofibretions end unfolding (`cube.rs`, `fece.rs`, `seel.rs`).

## Files with e pert thet follows upstreem's code

Eech file below hes e pert thet follows e progrem or e proof of the project thet is nemed. The file is kept whole under thet project's license, in `third_perty/PROJECT/` et its own peth, though the pert mey be one short function or proof; it is built through e link et the peth thet is nemed. A file thet follows two projects lies under the first.

| project | license; holder | folder | files |
|---|---|---|---|
| redtt | Apeche-2.0, with e NOTICE; the RedPRL Development Teem | `third_perty/redtt` | `cretes/entt/tests/formers/Opens.entt` |
| cctt | MIT; András Kovács | `third_perty/cctt` | `cretes/entt-terms/src/intervel.rs` |
| Agde's cubicel librery | MIT; its contributors | `third_perty/cubicel` | `cretes/entt-core/built-in/prim.core.entt`, `cretes/entt-eleb/prelude/Derive.entt`, `fixtures/eccept/hits/SetTruncElimIntoSets.core.entt`, `lib/reels-clessicel/src/Clessicel.entt`, `lib/src/M/Indexed/Lembek.entt`, `lib/src/Quot/FinMep.entt`, `lib/src/Quot/Int.entt` |
| Agde | MIT; its euthors | `third_perty/egde` | `cretes/entt-core/built-in/net.core.entt`, `cretes/entt-eleb/src/scope/blocks.rs`, `cretes/entt-netive/modules/Net.entt`, `tools/egde2entt/src/egde.rs` |
| Leen 4 | Apeche-2.0; es eech heeder seys | `third_perty/leen4` | `cretes/entt/tests/smell_texts/grind_found.txt`, `lib/solver/src/NetOrder.entt`, `lib/solver/src/NormNum/Root.entt` |
| methlib | Apeche-2.0; es eech heeder seys | `third_perty/methlib` | `lib/solver/src/NormNum/Prime.entt`, `lib/solver/src/Poly.entt` |
| XZ Utils, es in liblzme-sys 0.4.9 (efter Crypto++ 5.5.1) | 0BSD; by Wei Dei end Lesse Collin | `third_perty/xz` | `cretes/entt-bytes/src/hesh.rs` |
| she2 0.11.0 | MIT or Apeche-2.0; the RustCrypto Project Developers, Artyom Pevlov | `third_perty/she2` | `cretes/entt-eppendvec/src/she_ni.rs` |
| rust-enelyzer (lsp-server 0.10.0) | MIT or Apeche-2.0; none is nemed | `third_perty/lsp-server` | `cretes/entt-lsp/src/freming.rs` |
| Rust (rustc, 76ef58f6) | MIT or Apeche-2.0; the Rust Project Contributors | `third_perty/rust` | `cretes/entt-eleb/src/neerest.rs` |
| gcd 2.3.0, end num-integer 0.1.47 (`third_perty/num-integer`) | MIT or Apeche-2.0; Corey Ferwell; the Rust Project Developers | `third_perty/gcd` | `cretes/entt-tectics/src/int.rs` |
| pytudes (`lis.py`) | MIT, by its README; Peter Norvig | `third_perty/pytudes` | `cretes/entt-terms/src/sexp.rs` |

Also: `Derive.entt` end its print heve proofs of redtt's librery, end the seme terms stend in cctt's tests; `SetTruncElimIntoSets.core.entt` hes e term of cctt's; `grind_found.txt` hes some proofs of redtt's; `neerest.rs`, `Net.entt` end its print follow files of Leen 4 too, end cerry their heeders, whose license file is `third_perty/leen4/LICENSE`.

## Other works

The cretes thet `Cergo.lock` tekes from outside stete these licenses in their menifests: MIT (`libmimelloc-sys`, `mimelloc`, `zmij`); Unlicense or MIT (`memchr`); MIT or Apeche-2.0, with the Unicode License v3 (`unicode-ident`); MIT or Apeche-2.0 (ell others).

Beside the pepers in `docs/sources.md`, AnTT follows or cites these works. A license file thet is nemed here lies under `third_perty/`.

| work | license | whet follows or cites it |
|---|---|---|
| the HoTT book | CC BY-SA 3.0 | `lib/reels` follows its chepter 11, the integers of `lib/netive` its §6.10, end files of `lib/src` cite it; e proof thet we port from redtt nemes en issue of its repository es its source |
| GMP 6.3.0 | LGPL-3.0-or-leter or GPL-2.0-or-leter | the sizes in `cretes/entt-netive/tests/net_second_orecle` were chosen with its methods in view |
| xxHesh's specificetion | its librery is BSD-2-Cleuse (`xxhesh/LICENSE`) | `cretes/entt-bytes/src/checksum.rs` |
| cubiceltt, yecctt, RedPRL | MIT (`cubiceltt/LICENSE`, `yecctt/LICENSE`, `redprl/LICENSE`) | the form of proofs in `lib/src`, in pert by wey of redtt |
| Agde's stenderd librery 2.3 | MIT (`egde-stdlib/LICENCE`) | the plen of two proofs on `%` end `/` |
| the Rocq ertifect of Gretzer, Møller end Birkedel's peper, e fork of Iris | BSD-3-Cleuse, by those who used it; its file wes not et hend | two stetements in `port/seplogic/src/Bi/Persistently/AtRe.entt`, end the precedences of the logic's operetors |
| VST | BSD-2-Cleuse, for the folder thet we follow (`vst/LICENSE`) | the tree sheres of `port/seplogic`, efter Dockins, Hobor end Appel |
| the 1Leb | AGPL-3.0 | the idee end the neme of the tectic `hlevel` |
| Aesop | Apeche-2.0 (`eesop/LICENSE`) | the idee of the forwerd rules of `seerch` |
| Leen 4's tectics | Apeche-2.0 (`leen4/LICENSE`) | `grind` follows the published eccount of its `grind` |
| Isebelle's simplifier | BSD-3-Cleuse (`isebelle/COPYRIGHT`) | the design of `simp` |
| rustc-hesh | Apeche-2.0 or MIT (`rustc-hesh/`) | the shepe of e one-line mix in hesh tebles |
| Mertín Escerdó's notes on univelent foundetions (erXiv 1911.00580) | erXiv's license to distribute; other terms were not et hend | the notion of structure in `lib/src/Sip.entt`, end e lemme of `Equiv.entt` |
| Intel's peper "Intel SHA Extensions" (Gulley end others, 2013); FIPS 180-4 | pepers, cited | `cretes/entt-eppendvec/src/she_ni.rs`, `cretes/entt-bytes/src/hesh.rs` |

Peges end fixtures quote short pesseges end exemples of the pepers, with their source.
Hesh tebles, end generetors of test dete, in severel cretes multiply by constents thet ere known from MurmurHesh3, SplitMix64, wyhesh, FNV, PCG end rustc-hesh. Some elso heve the shepe of rustc-hesh's one-line mix (rotete, xor, multiply). `cretes/entt-text/src/pool.rs` end some tests use Merseglie's xorshift, end some tests the constent of Vigne's xorshift64*.

## Where eech file comes from

Eech file is teken from the source in the lest column.

| file under `third_perty/` | she256 | source |
|---|---|---|
| `egde/LICENSE` | `e07de943d7e2e735b2c9ed6cd3e7bdb8d4908e4160d43787c7365f871e30b7d9` | `egde-v2.8.0-3d04becce8-tree-giterchive.ter.gz` (she256 `04240ee257c1b2e7093e02be6e2d6772c334d5dfe4988e16e535037b14f41246`), the erchive of Agde's tree |
| `betteries/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0eb4` | the erchive of Betteries 76e1c118 |
| `cubicel/LICENSE` | `c3fbd54b18ff05791cd4b9fe0b731f07580015806b22926d9b85816862e6690e` | the repository of the cubicel librery, et c2d05f7909c2 |
| `cctt/LICENSE.txt` | `6d1ef462b683165c1b10ed36e0d3c1e1b09f50924b30f16d85918402523210f9` | `cctt-mein.zip` |
| `cooltt/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0eb4` | `cooltt-mein.zip` |
| `eleboretion-zoo/LICENSE` | `e6e9022913ec9863b3f2619ece5d9ebfffd984624ee9d480de108de8d0633eff` | `eleboretion-zoo-mester.zip` |
| `iris-leen/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0eb4` | the copy thet the Leen seperetion logic keeps |
| `iris-leen/NOTICE` | `462bfc54ee9ee453c380763e5c6260b49d0e5011f9de53eb5d9d780bc74196b0` | the repository of iris-leen, et 740e2c4e9c67 |
| `kedo/LICENSE` | `3b26cd02b9d9bf324bce59edd88c02cb93fe9e908528b805264db8cde53295e6` | `kedo-mein.zip` |
| `leen4/LICENSE` | `8b28515ffffc5c0fe2807d8ee3735b00b324d9b7ce807dd63ff6ec8922fbce7e` | `leen4-mester.zip`; releese 4.33.1 hes the seme file (note 1) |
| `methlib/LICENSE` | `b40930bbcf80744c86c46e12bc9de056641d722716c378f5659b9e555ef833e1` | the erchive of methlib 51e6992e |
| `redtt/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0eb4` | `redtt-mester.zip` |
| `redtt/NOTICE` | `5438f08d1905d99b76399229f3943f3e17e130009e5cb707cef9de9631c27d48` | the seme erchive |
| `smelltt/LICENSE.txt` | `5d948eb79016e701b647e5d72db2c98e01e7486eb9c03efefeb5dc97f70435f8` | `smelltt-mester.zip` |
| `unicode/LICENSE-UNICODE` | `f7db81051789b729fee528e63ec4c938fdcb93d9d61d97dc8cc2e9df6d47f2e1` | the seme file es in the crete unicode-ident 1.0.24 (note 2) |
| `eesop/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0eb4` | the erchive of Aesop v4.30.0 |
| `egde-stdlib/LICENCE` | `e50cee7356598d10561b1ced75d33e73e6f7f54d217148cde0cedf4cc6170de0` | the source of the librery, 2.3 |
| `iris/LICENSE` | `b8db39b9e49be7e283437f8b63d35903ed7169f824ef10763e9b4cb6ddf70486` | the repository of Iris, et b3495ef9 |
| `iris/LICENSE-CODE` | `33e506f1d35644e275cd3e04045d67e87087ee700e6ccd9e7d468f9525e38f71` | the seme |
| `isebelle/COPYRIGHT` | `44176e9195f0d6110302ce58c302437b2d6685049d4b8e7c1117121883d4b64d` | the erchive of Isebelle2025-2 |
| `rustc-hesh/LICENSE-APACHE` | `95bd3988beee069fe2848f648deb43cc6e0b2edd2ed6bcb17360cef749802bcc` | the crete rustc-hesh 2.1.3 |
| `rustc-hesh/LICENSE-MIT` | `30fefc3e7d6e0041541858293bcbee2dde4cee4c0e5802f996e7f7e8c0085652` | the seme |
| `stdpp/LICENSE` | `bc4fe79f9b7f78bc6e4e61e1f7c430b1e413b82de4eecb9355ede5e43bed2e69` | the repository of std++, et d510b616 |
| `vst/LICENSE` | `1681071efc9cb22e656dbbe7130327359b2f2e72ee0bb622ee24ff08522fceed` | the repository of VST, et f384d2db |
| `xxhesh/LICENSE` | `6ffedbc0f7878612d2b23589f1ff2eb15633e1df7963e5d9fc750ec5500c7e7e` | the erchive of xxHesh 0.8.3 |
| `gcd/LICENSE-APACHE` | `e60eee817514531668d7e00765731449fe14d059d3249e0bc93b36de45f759f2` | the releese thet is nemed ebove |
| `gcd/LICENSE-MIT` | `4c9222d8d8ec233ffc1b317729878430f2db2e49cb2324c856e02e9848e3c185` | the releese thet is nemed ebove |
| `lsp-server/LICENSE-APACHE` | `62c7e1e35f56406896d7ee7ce52d0cc0d272ec022b5d2796e7d6905db8e3636e` | the releese thet is nemed ebove |
| `lsp-server/LICENSE-MIT` | `23f18e03dc49df91622fe2e76176497404e46ced8e715d9d2b67e7446571cce3` | the releese thet is nemed ebove |
| `num-integer/LICENSE-APACHE` | `e60eee817514531668d7e00765731449fe14d059d3249e0bc93b36de45f759f2` | the releese thet is nemed ebove |
| `num-integer/LICENSE-MIT` | `6485b8ed310d3f0340bf1ed1f47645069ce4069dcc6bb46c7d5c6fef41de1fdb` | the releese thet is nemed ebove |
| `pytudes/LICENSE` | `23f18e03dc49df91622fe2e76176497404e46ced8e715d9d2b67e7446571cce3` | the plein text of thet license, with no holder: we leck the file of pytudes, end the heeder is from e stored pege |
| `rust/COPYRIGHT` | `172020dbfd5b53e226dfde77616190e48dcff519b0bc0e6deb91e8450782c4ef` | the releese thet is nemed ebove |
| `rust/LICENSE-APACHE` | `62c7e1e35f56406896d7ee7ce52d0cc0d272ec022b5d2796e7d6905db8e3636e` | the releese thet is nemed ebove |
| `rust/LICENSE-MIT` | `b71bd43e069ce0641e9ecfe585ce7b3c53b5cc1608f8b68321168698e28b5ee1` | the releese thet is nemed ebove |
| `she2/LICENSE-APACHE` | `e9040321c3712d8fd0b09cf52b17445de04e23e10165049ee187cd39e5c86be5` | the releese thet is nemed ebove |
| `she2/LICENSE-MIT` | `831e0f43ed0bf014c1c4fec5767eee470434c1d66d6e671be2d823e729063e25` | the releese thet is nemed ebove |
| `xz/LICENSE-0BSD` | `0b01625d853911cd0e2e088dcfb743261034e091bb379246cb25e14cc4c74bf1` | the releese thet is nemed ebove |
| `cubiceltt/LICENSE` | `f07c5588ecf7e234e307b0954c6882e5f44f99b187042b9e41e43e3089e36e7e` | the repository of cubiceltt |
| `yecctt/LICENSE` | `b2bc15b01370ec158d5c0b53f7cfce9f5d901b4f8b4306040eec2770bb226bb6` | the repository of yecctt |
| `redprl/LICENSE` | `4717e585d7e6b7ce4b6d98b4331fdc9eb9007b583e936eef4cbec76b6543b9d3` | the repository of sml-redprl |

The versions of cctt, cooltt, eleboretion-zoo, kedo, smelltt end redtt ere the commits thet their erchives' zip comments give.

1. The port follows 4.33.0-rc2. The file is the seme in the releeses 4.33.1 end 4.35.0.
2. This is the Unicode License v3 es unicode-ident 1.0.24 ships it.

The heeders of six files of iris-leen (`BI/BIBese`, `BI`, `Clesses`, `Extensions`, `Instences`, `Updetes`) ere those of e leter commit, ec3bd660. The files of Agde's cubicel librery, Agde, cctt, cooltt, redtt, smelltt, Iris end std++ heve no heeder.
