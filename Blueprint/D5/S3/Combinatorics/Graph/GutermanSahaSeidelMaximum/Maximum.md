# The maximum of the p-Seidel energy

## Abstract

For real p > 2 the p-Seidel maximum is (n−1) to the p plus n−1. The maximizing graphs are exactly the complete bipartite graphs and the unions of two disjoint cliques, allowing empty parts.

**Definition 1.1 (The p-Seidel energy).**

Lean statement: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.pEnergy`

*Formalization.* `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.pEnergy` (`✓ std3`).

*Citation.* Alexander Guterman, Shib Sankar Saha (2026). *Extremal problems on the p-Seidel energy of graphs*. DOI: [10.48550/arXiv.2606.17828](https://doi.org/10.48550/arXiv.2606.17828). URL: <https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1>.

*Commentary.*

For a simple graph on Fin n, use the existing real Seidel matrix S = J − I − 2A. Sum the p-th powers of the absolute values of its characteristic roots. The real symmetric spectral theorem supplies n real roots counted with algebraic multiplicity.

**Definition 1.2 (Diagonal sign switching).**

Lean statement: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsSignedSwitch`

*Formalization.* `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsSignedSwitch` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Guterman, Shib Sankar Saha (2026). *Extremal problems on the p-Seidel energy of graphs*. DOI: [10.48550/arXiv.2606.17828](https://doi.org/10.48550/arXiv.2606.17828). URL: <https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1>.

*Commentary.*

The Seidel matrix is εD(J−I)D for a real sign ε and a diagonal matrix D whose entries are all in {−1,1}.

**Definition 1.3 (The two graph families).**

Lean statement: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsTwoPart`

*Formalization.* `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsTwoPart` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Guterman, Shib Sankar Saha (2026). *Extremal problems on the p-Seidel energy of graphs*. DOI: [10.48550/arXiv.2606.17828](https://doi.org/10.48550/arXiv.2606.17828). URL: <https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1>.

*Commentary.*

A Boolean function assigns each vertex to one of two possibly empty parts. In the first family, adjacency holds exactly across parts. In the second, adjacency holds exactly for distinct vertices in the same part.

**Theorem 1.4 (Answer to Question 5.1).**

Lean statement: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result` (`✓ std3`). ∎

*Resolves.* `Problems/guterman-saha-2026-seidel-energy-maximum` (proved) by `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"guterman-saha-2026-seidel-energy-maximum","declaration_gid":"D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alexander Guterman, Shib Sankar Saha (2026). *Extremal problems on the p-Seidel energy of graphs*. DOI: [10.48550/arXiv.2606.17828](https://doi.org/10.48550/arXiv.2606.17828). URL: <https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1>.

*Commentary.*

For every natural n ≥ 2, every real p > 2 and every simple graph G on Fin n, the p-Seidel energy is at most (n−1) to the p plus n−1. Equality is equivalent to diagonal sign switching up to global sign. It is also equivalent to membership in the two graph families. The complete graph attains the bound for each n and p, so this is the maximum in the paper's domain of graphs with at least one edge as well. Intersect the two families with that domain to recover its maximizing graphs.

Each Seidel row has n−1 entries of absolute value one and diagonal zero. A largest absolute coordinate of a real eigenvector bounds the absolute eigenvalue by n−1. The trace of the square gives second moment n(n−1). The first moment bound 2(n−1) is Haemers' conjectured inequality, proved by Akbari, Einollahzadeh, Karkhaneei and Nematollahi and restated as Guterman and Saha's Theorem 2.1. The proof here uses Einollahzadeh's entrywise trace-norm argument, with positive and negative spectral parts, Gram Cauchy–Schwarz and Schur positivity.

The strict Hermite moment comparison forces every absolute eigenvalue at equality to be either 1 or n−1. The second moment gives an eigenvalue of absolute value n−1. At a largest coordinate of its eigenvector, equality in the row bound forces all absolute coordinates to agree. Normalizing gives a sign vector, and equality in each row then determines every off-diagonal sign.

Conversely, conjugation by the diagonal involution D preserves the roots of the characteristic polynomial. The signed matrix ε(J−I) has roots ε(n−1) once and −ε with multiplicity n−1. Its energy therefore equals the bound. Reading adjacency from the off-diagonal entries recovers the two graph families.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsSignedSwitch`
- Truth anchor: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.IsTwoPart`
- Truth anchor: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.pEnergy`
- Truth anchor: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result`
- Dependency: [D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments](PowerMoments.md)
- Dependency: [D5/S3/Combinatorics/Graph/KyFanGap/MandalMehatariDasSeidelMinimum](../KyFanGap/MandalMehatariDasSeidelMinimum.md)
