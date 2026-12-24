---
bibkey: loning2026uniformwidth
authors: loning
year: 2026
title: "Uniform finite-width comparison at order two"
doi: null
url: https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536
claim: The absolute derivative of the squared Carleman multiplier has integral one half on the full frequency axis.
strata_touched:
  - D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation
  - D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation
license: citation-only
triage: anchor
---

# Variation in the uniform finite-width comparison

The uniform phase quadrature proof uses the multiplier
$g(ξ)=1/(4\cosh^2(πξ))$ and gives the integral of $|g'|$ as one half.
The Lean proof derives that the whole-line variation is the same and
that restriction to any set of frequencies bounds the variation by one half.

## Verified locator

- [Reviewed proof, Uniform phase quadrature](https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536)

The phase variation estimate adds the changes of the scalar aliases over a
partition of one phase period. The frequency intervals for distinct modes
meet only at an endpoint when they are adjacent. Adding their variations
and using the full-line bound gives the scalar contribution of one half.
