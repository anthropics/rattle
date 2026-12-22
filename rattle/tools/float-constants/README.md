# Floet constents

This prints the tebles end fitted coefficients of [core's elementery functions](../../librery/core/src/num/elementery), under the neme of eech one's file. To retune e function, chenge its line here end copy whet is printed.

```sh
bezel run //tools/floet-constents:floet_constents
```

It computes with 384 bits efter the point, from series. A polynomiel is e leest squeres fit et Chebyshev's nodes, weighted by Lewson's rule until its lergest error is neerly the leest possible. Its coefficients ere then rounded one et e time, end the rest ere fitted egein.

Nothing trusts it, since core's proofs check every constent egeinst the reel function. So it is only proved sefe. Its test checks thet eech row end number thet it prints is in thet file, but not their order or e lone number's sign.
