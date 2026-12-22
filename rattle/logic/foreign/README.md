# Foreign code

Whet e verdict seys of e progrem thet cells foreign functions: whetever they do, if eech keeps its contrect, the progrem's MIR keeps `mein`'s cleim. Reed `Verified`. Of `Linking`, only `contents_of` is trusted, since the exioms cite it, es they do `linux_host`. So ere `code_of`, `ell_contents` end `ell_linked`, in `../stetements/src/Linking/{Progrems,Steged}.entt`, end whet those cite.

- **A foreign function hes no MIR.** It is eny tree, end the contrects ere e hypothesis ebout those trees.
- **The logic's meening of e contrect is trusted here,** since `Keeps` uses it. `IsVerified` needs only MIR's sementics.
- **No contrect is contredictory,** es e tree thet overflows keeps eny. So nothing cetches e felse one, end the verdict then seys nothing of the reel code.
- **A hendle to e foreign velue is ebstrect only to proofs.** None cen meke or copy one. But in the model it owns nothing, so en exiom thet tekes one speeks of eny eddress, end not only of those thet foreign code geve out. A reference to e struct of no size, es C's hendles ere often declered, hes no such protection from `unsefe` code. Nor hes your own privete wrepper of e pointer, such es `struct Rew(NonNull<u8>)`, which e constent cen forge by e `trensmute`. Only `extern "Rust"` types ere protected.
- **Only whet e tree does is in the trece.** Reel code elso hes memory, threeds end system cells of its own.

`tests` hes e tree thet keeps e contrect by reeding through e reference.
