# Moreira–Versteegen Question 9.3

## Abstract

The sumset obstruction in Moreira–Versteegen Question 9.3 exists exactly for positive epsilon at most one.

**Definition 1.1 (Density in a positive window).**

$$\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall M \in \mathbb{N}^{+},\; \forall N \in \mathbb{N}^{+},\; \operatorname{sourceIntervalDensity}\left(A, M, N\right) = \frac{\operatorname{card}\left(\operatorname{inter}\left(A, \operatorname{Icc}\left(M + 1, M + N\right)\right)\right)}{N}$$

*Formalization.* `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceIntervalDensity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

The offset M and length N are positive naturals. The closed window from M+1 through M+N contains exactly N integers. Filter the window by membership in A and divide its cardinality by N in the reals.

**Definition 1.2 (Infimum of the window densities).**

$$\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall N \in \mathbb{N}^{+},\; \operatorname{sourceWindowInf}\left(A, N\right) = \operatorname{inf}_{M \in \mathbb{N}^{+}} \operatorname{sourceIntervalDensity}\left(A, M, N\right)$$

*Formalization.* `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceWindowInf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

For each positive length N, take the infimum of the window densities over positive offsets M. The lower Banach density is the limit of these infima as N tends to infinity.

**Theorem 1.3 (Exact range of the density parameter).**

$$\forall epsilon \in \mathbb{R},\; 0 < epsilon \Rightarrow ((\exists k \in \mathbb{N},\; 0 < k \land (\forall H \in \mathbb{N}^{+} \to \mathbb{N}^{+},\; \lim_{N\in \mathbb{N}^{+}, N\to\infty} H\left(N\right) = \infty \Rightarrow (\exists A \in \operatorname{Set}\left(\mathbb{N}\right),\; A \subseteq \operatorname{Ici}\left(1\right) \land \left(\lim_{N\in \mathbb{N}^{+}, N\to\infty} \operatorname{sourceWindowInf}\left(A, N\right) = 1 - epsilon \land (\forall B \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall C \in \operatorname{Set}\left(\mathbb{N}\right),\; (B \subseteq \operatorname{Ici}\left(1\right) \land \left(C \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{ncard}\left(B\right) = k \land B + C \subseteq A\right)\right)) \Rightarrow (\forall delta \in \mathbb{R},\; 0 < delta \Rightarrow (\forall K \in \mathbb{N}^{+},\; \exists N \in \mathbb{N}^{+},\; K \le N \land \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} < delta)))\right)))) \Leftrightarrow epsilon \le 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3` (`✓ std3`). ∎

*Resolves.* `Problems/moreira-versteegen-2026-question-9-3` (proved) by `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moreira-versteegen-2026-question-9-3","declaration_gid":"D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

Fix a real epsilon greater than zero. There exists a positive integer k such that for every divergent H from positive naturals to positive naturals there is a set A of positive integers whose infima of length-N window densities converge to 1−epsilon, such that all sets B and C of positive integers with exactly k elements in B and B+C contained in A satisfy (2), if and only if epsilon is at most one. The same A works for every such pair. The limit of the infima equals their liminf, giving the source lower Banach density. The sumset consists of all sums, including sums with equal summands. The shift numerator counts C in the closed interval from 1 through N, and the denominator is H evaluated at N. Equation (2) asks for this real quotient to be arbitrarily small at arbitrarily late positive indices.

The construction chooses a cell length L at least two with epsilon times L at least one. It then chooses k large enough for the finite translate-hitting criterion. Both choices depend only on epsilon. The deletion quota of cell j is floor(epsilon (j+1)L) minus floor(epsilon jL) and lies between one and L.

Enumerate the k-point patterns so that each recurs at arbitrarily late stages. Choose increasing cell-aligned stage endpoints t(m), beginning at zero, with H(t(m+1)) at least (m+1)(t(m)+1), using the extension of H to zero in the assembly. In each stage the finite hitting theorem supplies a deletion set of the prescribed quotas. The complete-cell prefix deletion counts telescope. The surviving set before restriction to positive integers has count error at most 2L+1 from (1−epsilon)N in every length-N interval, uniformly over all nonnegative starts. Restriction preserves the counts in the positive source windows, so the infima of their densities converge to 1−epsilon.

At a stage for B, take N = t(m+1) and b = max B. A compatible shift c between 1 and N satisfies c < t(m) or c ≥ N−b, since every translate contained in the stage meets a deletion. There are at most t(m)+b+1 such shifts, including the possible endpoint N. The ratio is at most (b+1)/(m+1). Given a positive tolerance and a positive index threshold, choose a recurring stage late enough that the bound is below the tolerance and its endpoint is at least the threshold. The quotient at this endpoint is the positive-natural quotient in (2).

At epsilon equal to one the empty set suffices. When epsilon exceeds one, the printed question would require negative lower Banach density, which is impossible. The identity function is divergent, so the universal claim also fails in that range.

## References

- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3`
- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceIntervalDensity`
- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceWindowInf`
- Dependency: [D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage](FiniteStage.md)
