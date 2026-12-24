---
bibkey: loning2026largespacing
authors: loning
year: 2026
title: "The exact large-spacing coefficient at order two"
doi: null
url: https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344
claim: The Hankel trace norm has explicit bounds, the cell-symbol norm tends uniformly in phase to twice that trace norm, and the normalized phase average determines the large-spacing coefficient.
strata_touched:
  - D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol
  - D5/S3/Quantum/Analysis/Hankel/FiniteSections/CyclicApproximation
license: citation-only
triage: anchor
---

# The exact large-spacing coefficient at order two

The reviewed Appendix H proof bounds the trace norm of the Hankel operator with
kernel $k(x+y)$ between $1/16$ and $1/(8\sqrt{2})$, with a strict lower bound.
It controls the error uniformly in the phase by estimating the distant cell
crossings and comparing the adjacent cell pair with a self-adjoint Hankel
dilation. The phase average inherits the same error. The continuous kernel
value $k(0)=1/(4\pi^2)$ fixes the coefficient $8\pi^2\|H\|_1$.

The physical normalization also gives a finite-section estimate. Replacing a
truncated shift by the cyclic shift affects only wrapped rows. The finite
Fourier transform diagonalizes those cyclic shifts, and Lipschitz control of
the symbol norm bounds the error of the equispaced phase samples.

## Verified locator

- [Reviewed Appendix H proof, trace and sign, compression, and the large-spacing symbol](https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344)
