# Prochno–Strzelecki Conjecture 1.5

## Abstract

Reverse entropy covers and quotient volume prove the lower bound for every index in the original real Schatten conjecture.

**Definition 1.1 (Real Schatten gauge).**

Lean statement: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.gauge`

*Formalization.* `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.gauge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

A finite positive exponent uses the unnormalized singular-value power sum and the reciprocal power. The infinite exponent uses the Euclidean operator norm and has reciprocal zero.

**Definition 1.2 (Kolmogorov number of the real identity).**

Lean statement: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.kolmogorovNumber`

*Formalization.* `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.kolmogorovNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Take the infimum over all real linear subspaces of dimension strictly less than n. For each subspace, take the supremum over the source unit ball of the infimum of target-gauge errors over all points in the subspace.

**Theorem 1.3 (Quantitative lower bound).**

Lean statement: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.prochno_strzelecki_lower_dyadic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.prochno_strzelecki_lower_dyadic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Put m=N²−n+1 and let C be the explicit reverse-cover constant. For each eligible quotient, the projected source ball is compact with positive finite volume. A width bound a and a reverse cover at radius E give at most 2^(m−1) translates of its (aE)-dilate. Scaling volume in the quotient dimension gives aE≥2^(−(m−1)/m). The infimum over subspaces gives the stated quantitative bound.

**Theorem 1.4 (The original lower bound).**

Lean statement: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five` (`✓ std3`). ∎

*Resolves.* `Problems/prochno-strzelecki-2021-schatten-conjecture-1-5` (proved) by `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"prochno-strzelecki-2021-schatten-conjecture-1-5","declaration_gid":"D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

For each 0<q≤1 and q≤p≤∞ there is a single positive constant depending only on p and q. It works for every real N by N matrix size and every 1≤n≤N². The paper states this lower bound in Conjecture 1.5. Its Proposition 4.1 and Section 2.2 supply the matching upper estimate through d_n≤a_n.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five`
- Truth anchor: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.gauge`
- Truth anchor: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.kolmogorovNumber`
- Truth anchor: `D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.prochno_strzelecki_lower_dyadic`
- Dependency: [D5/S3/Quantum/Schatten/ReverseEntropy](ReverseEntropy.md)
