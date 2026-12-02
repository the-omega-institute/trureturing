---
bibkey: kacmurdockszego1953hermitian
authors: Mark Kac, William L. Murdock, and Gábor Szegő
year: 1953
title: On the Eigen-Values of Certain Hermitian Forms
doi: 10.1512/iumj.1953.2.52034
url: https://doi.org/10.1512/iumj.1953.2.52034
claim: Hermitian Toeplitz forms are finite matrices of Fourier coefficients of an integrable real symbol.
strata_touched:
  - D5/S3/Observer/Hilbert/NymanSmoothJumpSharpness.smooth_jump_lower_optimal
license: citation-only
triage: anchor
---

# Hermitian Toeplitz forms

## Verified locator

Section 1.3, printed page 769, equations (1.4) and (1.5) of [the journal scan](https://www.iumj.indiana.edu/IUMJ/FTDLOAD/1953/2/52034/pdf). The [journal entry](https://doi.org/10.1512/iumj.1953.2.52034) records DOI 10.1512/iumj.1953.2.52034.

The form uses the Fourier coefficient at the difference of its two indices. With the real Poisson symbol at radius `0 ≤ r < 1`, those entries are `r^|i−j|`. This is the single-coordinate Toeplitz matrix in the finite-prime application. The Lean proof checks its lower bound by a triangular factorization and uses products of those matrices on the prime-valuation coordinates.
