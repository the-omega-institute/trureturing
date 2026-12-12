---
bibkey: nist2026dlmfgammalaplace
authors: NIST Digital Library of Mathematical Functions
year: 2026
title: Gamma function, integral representations
doi: null
url: https://dlmf.nist.gov/5.9.E1
claim: Equation 5.9.1 evaluates the complex Laplace integral of a power.
strata_touched:
  - D5/S3/Analytic/Laplace/ComplexPowerKernel
license: citation-only
triage: anchor
---

# Laplace power integral

## Verified locator

[DLMF 5.9.1](https://dlmf.nist.gov/5.9.E1), release 1.2.8.

Set the positive real parameter `μ` to one and write `a` for `ν`. The integral of `x^(a−1) exp(−zx)` over positive real `x` then equals `Γ(a) z^(−a)`, where the powers are principal and both `a` and `z` have strictly positive real part.

The formal proof uses dominated differentiation in the scale. The accompanying Abel limit follows from the principal power at a nonzero imaginary argument.
