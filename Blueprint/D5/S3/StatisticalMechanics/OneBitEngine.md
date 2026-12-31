# The minimum persistent memory budget

## Abstract

Two memory states are necessary and sufficient for a uniform improvement at every aligned length.

For alphabet size d, each segment contains q aligned p-letter words, m = qp. Let H denote empirical word entropy across J segments, h(b) single-segment entropy, using natural logarithms and 0 ln 0 = 0. Set M = dᵐ, S is the sum of exp(−qh(b)) over all segments b.

Each stage acts on the segment and its own persistent coordinate. Its generator Q has nonnegative off-diagonal rates, zero row sums and detailed balance with weights exp(−E) for dimensionless energy E. The kernel exp(tQ), t ≥ 0, preserves inactive coordinates. Expected total work W sums outgoing minus incoming energies. Segment replacement retains memory and pays nothing.

admitsImprovement(d,p,q,c) requires a nonempty finite cascade with positive coordinate sizes whose product is at most c. Fix all stages, times, initial joint probability law and ε > 0 before every positive J and every deterministic tape. Require ln d − H/p − W/(mJ) ≤ ln(S)/m − ε.

**Theorem 1.1 (Two is the least feasible natural cap).**

$$\forall d \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall q \in \mathbb{N},\; 2 \le d \Rightarrow \left(0 < p \Rightarrow \left(0 < q \Rightarrow IsLeast\left(admitsImprovement\left(d, p, q\right), 2\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitEngine.minimum_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

IsLeast means feasibility at two and no smaller feasible cap. Zero excludes every positive product. At cap one, backward Jensen and detailed balance bound the sum of exp(W(b)) over single segments b by M for J = 1. With π(b) = exp(−qh(b))/S, some W(b) ≤ ln(Mπ(b)), precluding strict improvement.

Use one initially false bit followed by finite singleton refresh stages. Label a segment true exactly when all q aligned words are the all-zero word. Let r be the smaller π-class mass, 0 < r ≤ 1/2, and τ = r/(1000q). The finite-time bit transition and telescoping memory penalty give W ≥ ∑ⱼ ln(Mπ(bⱼ)) + (J−k)τr/300 − 3kτ − Jτr/600, where bⱼ are input segments and k is the minority count. Either majority works in ties. The engine is fixed independently of the tape. The proof chooses a majority label after seeing the tape.

Empirical entropy supplies q(JH − ∑ⱼ h(bⱼ)) ≥ k/(4q) ≥ k(3τ + τr/300), including k = 0. Division by mJ leaves the uniform margin ε = τr/(600m) = r²/(600000q²p) > 0. The coordinate product is two, hence every cap at least two suffices.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitEngine.minimum_budget`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkPathBound](FiniteStateWorkPathBound.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitEvidence](OneBitEvidence.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitGain](OneBitGain.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitImprovement](OneBitImprovement.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitRefresh](OneBitRefresh.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitTransport](OneBitTransport.md)
