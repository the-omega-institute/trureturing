# Laplacian clique bounds at every fixed interior edge probability

## Abstract

The strict clique-bound chain holds with high probability for each fixed interior p.

**Definition 1.1 (The comparison event on labeled simple graphs).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6Question2Event`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6Question2Event` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hareshkumar Jadav; Sudipta Mallik; Priyanshu Pant; Ranveer Singh (2026). *A Laplacian Spectral Approach to the Clique Number*. DOI: [10.48550/arXiv.2612.08737](https://doi.org/10.48550/arXiv.2612.08737). URL: <https://arxiv.org/abs/2612.08737v1>.

*Commentary.*

On Fin n with positive n, read the largest adjacency eigenvalue and the positive adjacency square sum. For the Laplacian D minus A, sum the squared gaps below the average degree, which is twice the edge count divided by n. Eigenvalues are real and counted with multiplicity. Each quotient has numerator n and denominator n minus the corresponding largest eigenvalue or square root.

The event requires all three denominators to be positive. The Wilf quotient is strictly smaller than the Elphick–Wocjan quotient, which is strictly smaller than the Laplacian quotient, which is strictly smaller than the graph's clique number. The event is empty at n equal to zero.

**Theorem 1.2 (The comparison holds for every fixed interior p).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6_question2`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6_question2` (`✓ std3`). ∎

*Resolves.* `Problems/jadav-et-al-2026-laplacian-clique-bound-question-6-2` (proved) by `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6_question2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jadav-et-al-2026-laplacian-clique-bound-question-6-2","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6_question2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hareshkumar Jadav; Sudipta Mallik; Priyanshu Pant; Ranveer Singh (2026). *A Laplacian Spectral Approach to the Clique Number*. DOI: [10.48550/arXiv.2612.08737](https://doi.org/10.48550/arXiv.2612.08737). URL: <https://arxiv.org/abs/2612.08737v1>.

*Commentary.*

For every fixed real p with 0 < p and p < 1, the extended nonnegative real probability of this event under SimpleGraph.binomialRandom (Fin n) p tends to one as n tends to infinity. The parameter p is embedded in the unit interval using the two inequalities. The preprint's Theorem 4.6 treats p equal to one half with a weak inequality at the clique number.

Explicit edge-word counts yield the adjacency and Laplacian expectation limits (0, 1, 0, 2) and (0, 2, 0, 9) in orders one through four. Covariance cancellation and connected support yield the inverse-order variance bounds. Chebyshev gives concentration under the same graph laws. The spectral estimates separate the squared energies and bound the Laplacian quotient. Independent fixed-size vertex blocks yield a clique strictly above that quotient with probability tending to one.

The statement uses each interior p fixed before the limit over graph size.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6Question2Event`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.section6_question2`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/RealTraceExpectations](Moments/RealTraceExpectations.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceProbability](Variance/TraceProbability.md)
