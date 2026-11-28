# Non-backtracking Kemeny equality and return times

## Abstract

Equality of the two vertex Kemeny constants forces locally uniform return times.

Breen, Kempton, Knudson and Shumway start the arc chain at the ordered edge (X₀,X₁). The vertex at time k is the tail of the dart (Xₖ,Xₖ₊₁). Definition 3.1 uses the expected first visit, including time zero, averaged over outgoing starting darts. Condition 3.2 uses the positive return after a specified first edge.

**Definition 1.1 (Uniform non-backtracking transition).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.transition`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.transition` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

From a dart a, a dart b has weight 1/(degree(a.snd) − 1) if b.fst = a.snd and b differs from the reverse of a. Every other transition has weight zero.

**Definition 1.2 (Censored first tail visit).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.firstTail`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.firstTail` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For horizon zero, the censored time is zero. At horizon n+1 it is zero if the starting tail equals the target, and otherwise one plus the censored time of the remaining horizon-n path from the next dart. This counts the first tail visit, truncated at the horizon.

**Definition 1.3 (Expected censored time).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedMean`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedMean` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Sum the censored time over all length-n futures, weighted by the product of the n transition weights.

**Definition 1.4 (Expected first tail visit).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingTime`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Take the supremum of the expected censored times over all natural horizons.

**Definition 1.5 (Expected censored positive visit).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedReturnMean`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedReturnMean` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Sum one plus the censored time from the next dart over the length-(n+1) futures, with their product weights. On the target fibre this is the first positive return censored at n+1.

**Definition 1.6 (Expected positive visit).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.returnTime`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.returnTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Take one plus the transition-row average of hittingTime. At an outgoing dart of the target this is the mean return conditional on that first dart.

**Definition 1.7 (Complement of the target fibre).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.outside`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.outside` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

This function is zero on darts with the given tail and one on all other darts.

**Definition 1.8 (Dirichlet matrix).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.dirichlet`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.dirichlet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Subtract the transition matrix with its target-fibre rows set to zero from the identity matrix.

**Definition 1.9 (Uniform stationary matrix).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.stationary`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.stationary` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Every entry is the reciprocal of the number of darts.

**Definition 1.10 (Arc fundamental matrix).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Take the inverse of the identity minus the transition matrix plus the uniform stationary matrix.

**Definition 1.11 (Target fibre indicator).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.tailIndicator`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.tailIndicator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

This function is one on darts with the given tail and zero on all other darts.

**Definition 1.12 (Stationary vertex mass).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMass`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMass` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Divide the vertex degree by the number of darts, which is twice the number of undirected edges.

**Definition 1.13 (Vertex first-hit means).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMeans`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMeans` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For vertices u and v, average the means of first hitting the tail fibre at v over all darts with tail u. The number of such darts is the degree of u.

**Definition 1.14 (Vertex projection of the fundamental matrix).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexFundamental`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexFundamental` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For vertices u and v, pair the outgoing fibre indicator at u with the arc fundamental matrix applied to the outgoing fibre indicator at v. Divide by the degree of u. This is the algebraic expression D⁻¹ T Zₑ Tᵀ in Definition 3.6.

**Definition 1.15 (Hitting-time Kemeny constant).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingKemeny`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingKemeny` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Average the vertex first-hit means over the starting and target vertices, weighting both by their stationary vertex masses.

**Definition 1.16 (Fundamental-matrix Kemeny constant).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.traceKemeny`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.traceKemeny` (`✓ std3`).

*Citation.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

Sum the diagonal entries of the vertex projection and subtract one.

**Theorem 1.17 (The finite first-visit mean and the Dirichlet system).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hitting_time_dirichlet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hitting_time_dirichlet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For every connected finite simple graph of minimum degree at least two, and every vertex v, the Dirichlet matrix B at v has unit determinant. At every dart, the censored expectations converge to the nonnegative hittingTime. The vector of these means satisfies B h = outside and equals B⁻¹ outside. The mean is zero on the target fibre and equals returnTime off the fibre. The censored positive-visit expectations converge to returnTime. For any real dart function x, the sum of x times (I − Q)x equals half the sum over ordered dart pairs (a,b) of Q(a,b) times (x(a) − x(b)) squared.

The energy proof uses uniform weights and reversal to obtain both stochastic sums. A homogeneous solution vanishes on the target fibre and has zero energy. Equality of its values across allowed transitions propagates a starting dart value to some outgoing dart at the target along any underlying graph walk. The inverse solution is nonnegative by the minimum principle, bounds every finite censored expectation from above, and agrees with their limit by the first-step recurrence. The argument covers periodic dart chains and cycles.

**Theorem 1.18 (Invertibility of the arc fundamental system).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental_inverts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental_inverts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For a connected simple graph on Fin n with all degrees at least two and no isomorphism to the cycle graph on Fin n, the identity minus the dart transition plus the uniform stationary matrix has unit determinant. The arc fundamental matrix is its two-sided inverse. A homogeneous solution has zero total sum and zero energy. Some vertex has at least three neighbors, so each pair of its outgoing darts can follow the reverse of a third outgoing dart. The equality of values propagates from that outgoing fibre to all other darts along graph walks, forcing the solution to be constant and hence zero. The proof applies to periodic chains.

**Theorem 1.19 (Breen et al., Question 2).**

$$\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{Connected}\left(G\right) \Rightarrow \left(\left(\forall v \in \operatorname{Fin}\left(n\right),\; 2 \le \operatorname{degree}\left(G, v\right)\right) \Rightarrow \left(\left(\neg \operatorname{Nonempty}\left(\operatorname{Iso}\left(G, \operatorname{cycleGraph}\left(n\right)\right)\right)\right) \Rightarrow \left(\operatorname{hittingKemeny}\left(G\right) = \operatorname{traceKemeny}\left(G\right) \Rightarrow \left(\forall v \in \operatorname{Fin}\left(n\right),\; \forall a \in \operatorname{Dart}\left(G\right),\; \forall b \in \operatorname{Dart}\left(G\right),\; \operatorname{fst}\left(a\right) = v \Rightarrow \left(\operatorname{fst}\left(b\right) = v \Rightarrow \operatorname{returnTime}\left(G, v, a\right) = \operatorname{returnTime}\left(G, v, b\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.question_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. Breen; T. Kempton; A. Knudson; M. Shumway (2026). *On defining Kemeny's constant for non-backtracking random walks*. DOI: [10.1016/j.laa.2026.02.034](https://doi.org/10.1016/j.laa.2026.02.034). URL: <https://arxiv.org/abs/2510.06650v1>.

*Commentary.*

For every natural n and every connected simple undirected graph on Fin n with decidable adjacency, degree at least two at every vertex, and no graph isomorphism to the n-cycle, equality of the hitting-time and trace Kemeny constants implies the following conclusion. For every target vertex v and every pair of darts with tail v, their conditional mean positive return times to v are equal. Connectedness includes nonemptiness. The conclusion is Condition 3.2 because each neighbor of v selects exactly one outgoing dart.

For each target, center the conditional return times on its outgoing fibre at the reciprocal of its stationary vertex mass, and extend the resulting vector by zero. It has total sum zero. If that vector is u, the contribution of this target to the Kemeny difference equals the pairing of u with the arc fundamental matrix applied to u, multiplied by degree(v) divided by the squared dart count times (degree(v) − 1). The coefficient is positive. Reversal and the exclusion of the reverse dart give the fibre identity. The energy identity shows that each such pairing is nonnegative and can vanish only when the centered vector is zero. Thus equality of the Kemeny constants forces the return times to be constant on every outgoing fibre. The argument uses the algebraic projection in Definition 3.6 and includes periodic dart chains.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.dirichlet`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.firstTail`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.fundamental_inverts`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingKemeny`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hittingTime`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.hitting_time_dirichlet`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.outside`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.question_two`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.returnTime`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.stationary`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.tailIndicator`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.traceKemeny`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.transition`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedMean`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.truncatedReturnMean`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexFundamental`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMass`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/TailHittingTime.vertexMeans`
- Dependency: [D5/S3/Estimation/SequentialDecisionRisk/FiniteMarkovEverHit](../../Estimation/SequentialDecisionRisk/FiniteMarkovEverHit.md)
