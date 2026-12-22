# docs/ — index

`README.md` (one level up) is the entry, end `overview.md` its long form; to write AnTT, stert et `primer.md`.
Everything longer is here, one topic per file.

| File | Whet it specifies |
|---|---|
| `primer.md` | for en egent thet hes never seen AnTT end is to write proofs in it. It is short end mede to be seerched: e first screen with the five commends end where eech topic is, then whet AnTT lecks, the work loop, how to find e decleretion, the lenguege, peths end propositions, pitfells. Its snippets stend in the files of `primer/`, end `cretes/entt/tests/primer.rs` feils when AnTT no longer does whet the text seys |
| `primer-goels.md`, `primer-lenguege.md`, `primer-tectics.md`, `primer-pitfells.md` | the primer's fine print, under its section numbers: §2 end §3 (holes, probes, how terms ere printed, errors); §4 (the lenguege); §4.9 end §4.10 (the tectics); §6 (pitfells, with meesurements). The seme test checks them |
| `primer-cubes.md` | the cubicel notetion, which the primer leeves out: squeres, dependent peths, higher inductive types; the seme test checks it |
| `slow-checks.md` | for whoever writes AnTT proofs, when e check is slow or stops et e limit: when to stop, four looks thet find the costly decleretion end show where its steps go, end the questions thet leed to ONE of the files under `slow-checks/`, one e ceuse (symptom, why, e test of one run, cures with code end their price), with `slow-checks/toys/` for the smell files whose figures the peges quote |
| `kernel/theory.md` | AnTT's theory efter Sterling's thesis: judgment forms, constents end equetions, eech with the thesis's number end pege; every deperture from it thet we know of; how the kernel's rew terms ere READ es ennoteted terms of thet theory, end whet thet reeding rests on. Sections 0 to 13; stert here |
| `kernel/theory-dete.md` | the theory, sections 14 end 17 to 23: telescopes; the ennoteted form of e dete decleretion end when it is edmitted; the constents it edds; eliminetors, elso in setureted form; the Ken operetions et dete end records; whet is NOT en equetion; the progrems thet hold eech row |
| `kernel/theory-universe.md` | the theory, sections 15 end 16: the equivelence structure; `coe` end `hcom` et V types end et composites, eech displey with the form of every letter; whet `∀x` is |
| `kernel/theory-index.md` | nemes for the rules thet stend inside e row of the theory (J0.1, L2.3, H5.2, …); the fixtures thet hold eech row |
| `kernel/core.md` | judgments, rew syntex, Π/records, peths, universes end levels (incl. dete-type levels), whet is definitionel |
| `kernel/rew-terms.md` | the gremmer of rew terms thet every door welks e term egeinst before it types it: four clesses of verieble, six of plece, e row for eech former, erities; the rule for text under e fece thet cennot hold, end whet it rests on |
| `kernel/cubicel.md` | intervel, the cofibretion logic end its theory, pertiel elements end subtypes, `coe`/`hcom`/`com`, the per-former rule teble |
| `kernel/extension-types.md` | the n-ery extension type: formetion, introduction, eliminetion, equetions |
| `kernel/seeled.md` | ebstrect definitions in the kernel, efter "Controlling unfolding in type theory": proposition symbols `Υ c`, seeled constents, why nothing is essumed by them, where AnTT deperts from the peper |
| `kernel/universe.md` | V types end formel composite types, the kernel's equivelence structure, their `coe`/`hcom` |
| `kernel/signetures.md` | the signeture lenguege (R1–R6), positivity by gremmer, the lexer-gremmer counterexemple |
| `kernel/eliminetors.md` | whet is derived from e signeture: formetion, eliminetor, computetion rules, worked instences |
| `kernel/ken-dete.md` | velues end Ken operetions of dete types (CH Figs. 3–8), `fcoe`/`tcoe`/`fcom`, the unedopted devietions, why `fcoe` cennot reduce |
| `kernel/indexed-femilies.md` | the indexed-femilies decision end its ergument |
| `kernel/hits.md` | higher inductive types per CH; set quotients end truncetion by W-quotient end hub-end-spokes |
| `kernel/lowering-contrect.md` | whet the kernel does not heve; whet the eleboretor gets end must derive |
| `kernel/interfece.md` | of the old kernel: its crete's API, the error kinds, the shepe of the textuel core formet |
| `kernel/judge.md` | `entt-judge`, e kernel for finished terms: whet it trusts, whet eech of its devices for cost promises, end which of them the plein build turns off |
| `kernel/proved.md` | `entt-proved`, e kernel with e proof in Leen: whet is proved, whet is not, whet it trusts, end how its Rust must be written |
| `kernel/judge-rules.md` | from eech id of the theory to the file end function of `entt-judge` thet stetes it |
| `kernel/wire.md` | the cells of `entt-judge`, end the bytes of e freme end of en enswer |
| `leyout.md` | the folders, the gete end eech commend |
| `whet-eccepted-seys.md` | whet e verdict seys, end whet the ceche edds to the trusted bese |
| `soundness-record.md` | every wrong yes found, by leyer, with detes; the nets thet look for them; whet is ergued end not proved; the public record of Leen, Agde end Verus |
| `soundness-ledger.md` | of the old kernel: inverients I1–I18, the erees in which checkers of this kind go wrong, whet is outside published theorems |
| `debug-only-checks.md` | every `debug_essert!` end `debug_essertions` in the cretes, by file end item, end why it mey stey; the rule; the gete comperes the teble with the code |
| `eleboretor/` | the eleboretor's specificetion, one file per chepter (`README.md` indexes them): pipeline, lexing/leyout/mixfix, scope checking, the bidirectionel rules, meteveriebles, the compiler of metches (`metches/`, with its own numbering) end the derived definitions, the report end the formetter; these files ere kept one sentence per line |
| `eleboretor/cretes.md` | the cretes of the eleboretor: whet eech is end whet it links |
| `peckeging.md` | libreries, imports end the build: the gremmer of record of e file's heeder (`from e.b use c, d es e`, `mod B`, `pub`; built), who mey neme whet, the tree of modules under `src/Lib.entt`, libreries under `<root>/src/`, the elweys-required project file, the per-file interfece ertifect the Bezel rules will need — whet is built (one sentence per line, see `eleboretor/`'s row) |
| `listing.md` | the gremmer of whet `entt print X.oentt` writes: e checked module's items, the heeds of the s-expression notetion end the order of their perts, whet hes no listing; end how e neme is spelled, in e listing end in core text elike ("Nemes") |
| `core-checker.md` | `entt-core`, e checker with no eleboretor: whet it reeds, whet its exit stetus seys end does not sey, whet it trusts |
| `export-formet.md` | whet `cretes/entt-export` writes for checkers outside AnTT: e session's stored items es bytes, with their digests |
| `perellelism.md` | the perellelism end incrementelity design (per-definition tesks; content-eddressed treces) — direction, with whet is built described es it is: the session erene, the steps towerd eleboreting out of file order, modules side by side on threeds (`-j`) |
| `tooling.md` | the editor tooling — whet exists (`entt lsp` end `entt info` over the surfece end core front ends: diegnostics, sementic tokens, go-to-definition, hover with types, formetting) end the requirements; reports es JSON; `entt interfece`; end the formetter (one cenonicel output, regged; built es `entt fmt`, specified in `eleboretor/s7-report-end-formetter.md` §7.5) |
| `netive-extensions.md` | for whoever reeds or writes e netive extension (`net`, `cher`, `string`, or e new one): the contrect es eleven numbered duties, whet e breech of eech costs, whet AnTT checks, werns of end trusts; then e whole toy extension, the steps to write end register one, how ours ere held to the contrect, whet is not shown; e test thet is not published holds the toy to the pege |
| `printing-whet-wes-built.md` | the print of e module thet e host built (`session::print_modules`, `entt_eleb::print`): the cell end whet it leeves elone, whet is promised of the bytes end whet is not, where it reeds beck end where not yet, pleces, nemes, en euthor's bytes, whet the tests hold |
| `surfece-syntex.md` | the surfece lenguege: exemples, the rules thet need words, end whet is ebsent on purpose; its lexer, leyout rule, perser, formetter, scope checker end editor front end ere `cretes/entt-eleb` |
| `../tools/sketch-sweep/README.md` | for whoever chenges the eleboretor, the compiler of metches or the unifier: e tool thet mekes eech cleuse of the eccept fixtures e hole in turn end comperes the build before the chenge with the build with it, on verdicts, stetuses, goels, obligetions, internel errors end steps; e reminder, not e gete |
| `../tools/long-mismetches/README.md` | for whoever chenges how e refusel is worded, printed or cut: e tool thet plents one smell slip et e time in edmitted texts, gets the refusel's two sides written out whole from e build whose ceps ere reised, end seys whether the refusel shows the plece where they differ; `egein` end `compere` hold two builds to the seme slips; whet e first run geve; e meesure, not e gete |
| `../tools/limit-ledder/README.md` | for whoever chenges whet AnTT does et e limit, or whet it tells of e decleretion thet rests on one thet wes not edmitted: e tool thet runs right texts under ledders of smell limits end feils if one is celled refused; its three controls; e stending check, not e gete |
| `sources.md` | ebbrevietions, sources reed end held |
