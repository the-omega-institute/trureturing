---
bibkey: hyde2018normal
authors: Trevor Hyde
year: 2018
title: "Normal elements in finite fields"
doi: null
url: https://arxiv.org/abs/1809.02155
claim: "The number of elements of the field with q^n elements whose conjugates form a basis over the field with q elements is q^n times the product of (1 - q^(-o_e(q)))^(phi(e)/o_e(q)) over the divisors e of the part of n prime to q."
strata_touched:
  - D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases
  - D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions
  - D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice
license: citation-only
triage: anchor
---

# Normal elements in finite fields

## Verified locator

[arXiv:1809.02155](https://arxiv.org/abs/1809.02155), 6 September 2018.

- The introduction recalls the normal basis theorem and cites Theorem 13.1 of Lang,
  Algebra, for it.
- Theorem 1 gives the number of normal elements of a finite extension of finite fields. If the degree `n`
  is a power of the characteristic, the product has the single factor for `e = 1` and the number is
  `q^n - q^(n-1)`.
- The proof of Theorem 1 identifies the group algebra of the cyclic Galois group with the quotient of the
  polynomial ring by `x^n - 1`. It counts the irreducible factors of `x^n - 1` by orbits of the Frobenius
  map on roots of unity, `φ(e)/o_e(q)` for each divisor `e` of the part of `n` prime to the characteristic.
- The final remarks attribute to S. Perlis, Normal bases of cyclic fields of prime-power degree, Duke
  Mathematical Journal 9 (1942), 507-517, a criterion which detects normal elements by a nonzero trace.
- The paper does not discuss chains of invariant subspaces.
