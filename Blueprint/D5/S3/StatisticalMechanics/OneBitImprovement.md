# Why one memory state cannot improve the worst-case work guarantee

## Abstract

A single segment rules out a uniform work improvement for every singleton memory engine.

Fix an alphabet of size d ≥ 2 and positive integers p and q. Each segment of length m = qp consists of q consecutive words of length p. A tape contains J ≥ 1 segments. Write H for the entropy of the empirical distribution of all Jq words, using natural logarithms and assigning zero contribution to zero frequencies. For a single segment b write H(b) for that entropy. The sum S of exp(−q H(b)) over the M = dᵐ possible segments determines the memoryless benchmark log(S)/m.

A finite cascade has at least one stage. Each stage acts for a fixed nonnegative time on the current segment and its own memory coordinate. Its rate matrix has nonnegative off-diagonal entries, zero row sums and detailed balance with weights proportional to the exponential of minus the energy. Exponentiating the time-scaled matrix gives the transition probabilities. A transition pays the outgoing energy minus the incoming energy. The next segment replaces the old one and retains the joint memory distribution.

The predicate singletonImprovement(d,p,q) asks for one such cascade, a fixed initial memory distribution and a positive margin. Each coordinate has positive size and the product of the sizes is at most one. For every positive J and every deterministic tape, its expected total work W must make log(d) − H/p − W/(mJ) at most log(S)/m minus that same margin.

When p = q = 1 and d = 2, a single segment has zero empirical entropy and S = 2. A stage with zero energy and zero rates pays zero work. Its shortfall therefore meets the benchmark exactly on both possible single segments.

**Theorem 1.1 (A single-segment obstruction).**

$$\forall d \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall q \in \mathbb{N},\; 2 \le d \Rightarrow \left(0 < p \Rightarrow \left(0 < q \Rightarrow \left(\neg singletonImprovement\left(d, p, q\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitImprovement.no_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every coordinate has size one. A stage can therefore be identified with a reversible transition on the segment alone. Compute the conditional expected remaining work backwards, starting with zero after the last stage. An exchange of two finite sums identifies this recursion with the forward update of distribution and work.

For each incoming state apply Jensen’s inequality to the exponential of the expected energy increment plus continuation. Detailed balance turns the transition probability times the exponential of the increment into the reverse transition probability. Summing over incoming states removes that probability by the row-sum identity. Thus the sum of exponentials of conditional expected work is at most M.

Assign each segment b probability exp(−q H(b))/S. If the expected work on each b exceeded the logarithm of the product of M and that probability, summing the exponentials would exceed M. At a segment where the inequality fails, the shortfall is at least log(S)/m. The requested positive margin already fails for J = 1.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitImprovement.no_singleton`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkPathBound](FiniteStateWorkPathBound.md)
