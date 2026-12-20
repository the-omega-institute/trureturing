---
bibkey: stacks2026principalopendimension
authors: The Stacks Project Authors
year: 2026
title: Dimension of nonempty opens and localization of prime spectra
doi: null
url: https://stacks.math.columbia.edu/tag/0B19
claim: A nonzero principal open of the spectrum of a finite-type domain over a field has the same dimension as the spectrum.
strata_touched:
  - D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension.ringKrullDim_away_eq
license: citation-only
triage: anchor
---

# Dimension of a nonempty principal open

Lemma 33.20.3 assumes that `k` is a field and `X` is a locally algebraic
`k`-scheme. Part (3) gives `dim(U) = dim(X)` for each nonempty open `U`
when `X` is irreducible. The dimension comparison uses this open-set
equality. [Lemma 33.20.3](https://stacks.math.columbia.edu/tag/0A21),
[part (3), tag 0B19](https://stacks.math.columbia.edu/tag/0B19)

For a finite-type `k`-algebra `A` that is a domain, `Spec(A)` is locally
algebraic over `k` and irreducible. For nonzero `t` in `A`, the zero prime
lies in `D(t)`. Taking the multiplicative set of powers of `t` in Lemma
10.17.5 identifies the prime spectrum of `A[1/t]` homeomorphically with
`D(t)`, since a prime avoids those powers exactly when it avoids `t`.
The principal open is affine, and Lemma 26.5.4 identifies its ring of
sections as `A[1/t]`. The dimension of an affine scheme equals the Krull
dimension of its coordinate ring, giving the stated equality.
[Lemma 10.17.5, tag 00E3](https://stacks.math.columbia.edu/tag/00E3),
[Lemma 26.5.4, tag 01HV](https://stacks.math.columbia.edu/tag/01HV)

## Verified locator

- Lemma 33.20.3(3): https://stacks.math.columbia.edu/tag/0B19
