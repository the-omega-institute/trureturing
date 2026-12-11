---
bibkey: meaghermonterdenguyen2026sedentary
authors: Karen Meagher, Hermie Monterde, Tung T. Nguyen
year: 2026
title: "Sedentariness in Cayley graphs"
doi: 10.48550/arXiv.2611.00567
url: https://arxiv.org/abs/2611.00567v1
claim: "Lemma 3.3 identifies the twin-difference eigenvalue. Theorem 2.2(2), equation (2.3), characterizes sedentariness at half spectral mass by the existence of an integer gap relation with odd coefficient sum. Section 9 asks for a bound for sedentary strongly cospectral twins."
strata_touched:
  - D5/S3/Quantum/Dynamics/StronglyCospectralTwinAmplitudeBound
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification
  - D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification
  - D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum
license: citation-only
triage: anchor
---

Theorem 2.2(2) gives the sedentariness criterion when a spectral projector has diagonal
entry one half. Equation (2.3) uses an integer relation among the differences between
the other supported eigenvalues and that eigenvalue, with an odd sum of coefficients.
Lemma 3.3 identifies the eigenvalue of the difference of the twin vertex vectors as
(-1) for adjacent twins and (0) for nonadjacent twins.

Section 9, printed page 27, asks:

> In general, it would be interesting to find a bound for sedentary twins that admit strong cospectrality.

## Verified locator

- Lemma 3.3, printed page 5, identifies the twin-difference eigenvalue.
- Theorem 2.2(2), equation (2.3), printed page 4, gives the qualitative criterion at half mass.
- Section 9, printed page 27, asks for a quantitative lower bound.
- For an integral Cayley graph $\Gamma(G,S)$ on a finite group $G$, let $p$ be a prime dividing $|G|$ and let $P$ be a normal Sylow $p$-subgroup. If $|S \cap gP| \equiv 0 \pmod p$ for every coset $gP$, then $p$ divides every adjacency eigenvalue. If the Cayley graph is also normal, divisibility of every eigenvalue by $p$ implies the same congruence on every coset. [Theorem 8.7](https://arxiv.org/html/2611.00567v1#S8.Thmthm7)
- Section 9 asks about equal $p$-adic valuations and an analogous result for powers of $p$. [Section 9](https://arxiv.org/html/2611.00567v1#S9.p5.1)
- DOI <https://doi.org/10.48550/arXiv.2611.00567>
- Versioned record <https://arxiv.org/abs/2611.00567v1>

## Direct and Cartesian complete graph products

Section 1, equation (1.2), defines vertex sedentariness by a positive lower bound on the modulus of a diagonal entry of the adjacency propagator over positive times. A graph is sedentary when every vertex is sedentary.

Corollary 5.13 gives direct-product sedentariness when the orders minus one have a common divisor greater than one. Section 9, p. 27, asks:

> Is it the case that the Cartesian product of complete graphs is sedentary if and only if their direct product is?

The formal classification covers zero through four factors of order at least two. For exactly four factors, both products are sedentary precisely when each factor has order at least three. Direct products with five or more factors of order at least three and no common divisor of the shifted orders remain outside its scope.
