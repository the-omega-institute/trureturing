---
bibkey: machiavelorocadas2026lipschitz
authors: António Machiavelo, Luís Roçadas
year: 2026
title: Some connections between the arithmetic and the geometry of Lipschitz integers
doi: 10.1353/mpr.2026.a991766
url: https://arxiv.org/abs/1201.5817
claim: Let α be a quaternion with integer coordinates and m an odd positive divisor of its norm such that no prime factor of m divides α. Then α has a right divisor of norm m with integer coordinates, and it is unique up to left multiplication by units.
strata_touched:
  - D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff
license: citation-only
triage: anchor
---

# Divisors of quaternions with integer coordinates

## Verified locator

The published version is Mathematical Proceedings of the Royal Irish Academy 126A(1) (2026), pp. 1–14, DOI 10.1353/mpr.2026.a991766. The locators below were read in the preprint [arXiv:1201.5817v3](https://arxiv.org/abs/1201.5817), dated 4 August 2025. The page and result numbers of the published version were not compared.

- Theorem 3.2, p. 4, states the claim above and its analogue for left divisors. The quaternion α is called primitive modulo m when gcd(a, b, c, d, m) = 1 for its coordinates a, b, c, d.
- The paragraph before it attributes the result to Theorem 1 of Gordon Pall, "On the arithmetic of quaternions", Transactions of the American Mathematical Society 47 (1940), pp. 487–500, DOI 10.1090/S0002-9947-1940-0002350-6. Pall's paper was not consulted for this note.
- The first remark after the proof, p. 5, shows with 1 + i + j + k that uniqueness fails for even m.

## Relation to the D5 statements

`prime_dvd_normSq_iff` states that a prime ℓ divides the norm of z exactly when z has a right factor of norm ℓ, both factors having integer coordinates. For odd ℓ that does not divide z the existence of the factor is the case m = ℓ of Theorem 3.2. The D5 statement also covers ℓ = 2 and primes that divide z. It does not state uniqueness.
