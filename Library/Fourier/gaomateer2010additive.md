---
bibkey: gaomateer2010additive
authors: Shuhong Gao and Todd Mateer
year: 2010
title: "Additive Fast Fourier Transforms over Finite Fields"
doi: 10.1109/TIT.2010.2079016
claim: "If m is a power of two, an element of trace one in the field with 2^m elements generates, by iterating z^2 + z, a basis whose first k members span the set of zeros of the k-th iterate."
strata_touched:
  - D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases
  - D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice
  - D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords
license: citation-only
triage: anchor
---

# Additive Fast Fourier Transforms over Finite Fields

## Verified locator

IEEE Transactions on Information Theory 56, no. 12 (2010), 6265-6272,
[DOI:10.1109/TIT.2010.2079016](https://doi.org/10.1109/TIT.2010.2079016). The statements below were read in
the author's version of the article.

- Section IV takes `m` a power of two and an element `β_m` of trace one in the field with `2^m` elements,
  and sets `β_{i-1} = β_i^2 + β_i`. It states that `β_1 = 1` and that `β_1, ..., β_m` is a basis over the
  field with two elements. The basis is attributed to D. G. Cantor, On arithmetical algorithms over finite
  fields, Journal of Combinatorial Theory, Series A 50 (1989), 285-300.
- Lemma 1 (a) of the appendix says that the `k`-th iterate `s_k` of `x^2 + x` sends `β_{i+k}` to `β_i`.
  Part (c) says that the roots of `s_k` are the linear combinations of `β_1, ..., β_k`.
- Section IV also notes that `s_k(x) = x^(2^k) + x` when `k` is a power of two. The appendix identifies the
  value of `s_{m-1}` at `β_m` with the trace of `β_m`.
- The article treats characteristic two. It does not mention the Gray code, maps that are not linear, or
  the number of these bases.
