---
bibkey: nist2010dlmfjacobi
authors: NIST Digital Library of Mathematical Functions
year: 2010
title: "DLMF Chapter 18, classical Jacobi polynomials"
doi: null
url: https://dlmf.nist.gov/18
claim: "The Jacobi entries give the finite expansion, Rodrigues formula, endpoint normalization, orthogonality and squared norm."
strata_touched:
  - D5/S3/Analytic/ShiftedJacobi
license: citation-only
triage: anchor
---

## Verified locator

[DLMF Chapter 18, Orthogonal Polynomials](https://dlmf.nist.gov/18).

Set the DLMF degree to ℓ, the parameters to α = a and β = 0, and
q = (1 − x)/2. Expanding the terminating hypergeometric representation in
[equation 18.5.7](https://dlmf.nist.gov/18.5#E7) gives coefficient (−1)^i choose(ℓ,i) choose(ℓ+a+i,ℓ) for 0 ≤ i ≤ ℓ.
The finite series gives zero coefficients above ℓ.
[Table 18.5.1](https://dlmf.nist.gov/18.5#T1) gives Rodrigues. Under the
substitution, the signs and powers of two cancel, leaving the ℓ-th
derivative of q^(ℓ+a)(1−q)^ℓ divided by ℓ! q^a. Clearing q^a gives the
polynomial identity also at q = 0.
[Table 18.6.1](https://dlmf.nist.gov/18.6#T1) gives the value (−1)^ℓ at
x = −1, hence q = 1. [Table 18.3.1](https://dlmf.nist.gov/18.3#T1) gives
the classical orthogonality and, after rescaling the measure, the squared
norm 1/(2ℓ+a+1) in weight q^a on [0,1].

The application of these formulas to the ambient unit-interval pairing and
the Cauchy endpoint flag is developed in equations (8)–(10) of the
[reviewed Books proof](https://github.com/the-omega-institute/trureturing-books/issues/10415#issuecomment-7689263029).
