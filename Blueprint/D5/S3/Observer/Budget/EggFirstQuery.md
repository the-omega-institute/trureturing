# How large can the intact child be?

## Abstract

A total leaf count can conceal an impossible first query. Nine eggs on the five-dimensional grid of side six require at least fourteen drops.

In the Cao, Chen and Miller model of PR #8533, side i has N(i) possible values numbered from zero. A query q ranges from zero to N(i) on each axis. The egg stays intact exactly when x(i) ≥ q(i) for all i. A break uses one egg and reveals no coordinate. A strategy may stop early.

Write C(e,h) for the binary leaf capacity with e eggs and h drops. It is one if either argument vanishes. Otherwise add the capacities C(e−1,h−1) and C(e,h−1). Write U(q) for the box of intact points, M for the product of side lengths and V(q) for the product of the remaining lengths N(i)−q(i). All differences below are natural subtraction.

**Theorem 1.1 (The leaf bound holds on any candidate set).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \forall s \in \operatorname{EggStrategy}\left(N, e, h\right),\; \forall S \in \operatorname{Finset}\left(\operatorname{Point}\left(N\right)\right),\; \left(\forall x \in S,\; \operatorname{prediction}\left(s, x\right) = x\right) \Rightarrow \operatorname{card}\left(S\right) \le \operatorname{C}\left(e, h\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggFirstQuery.leaf_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A terminal guess recovers at most one point. At a query, partition S by the observed bit and apply induction with the two different egg budgets.

**Theorem 1.2 (Counting intact points).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall q \in \operatorname{Query}\left(N\right),\; \operatorname{card}\left(\operatorname{U}\left(q\right)\right) = \prod_{i \in \operatorname{Fin}\left(d\right)} (\operatorname{N}\left(i\right) - \operatorname{q}\left(i\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggFirstQuery.upperBox_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract q(i) from every intact coordinate. Adding q(i) gives the inverse map. A terminal interval may be empty.

**Theorem 1.3 (Two bounds on one volume).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \forall q \in \operatorname{Query}\left(N\right),\; \forall b \in \operatorname{EggStrategy}\left(N, e, h\right),\; \forall a \in \operatorname{EggStrategy}\left(N, e + 1, h\right),\; \operatorname{Correct}\left(\operatorname{drop}\left(q, b, a\right)\right) \Rightarrow \left(M - \operatorname{C}\left(e, h\right) \le \operatorname{V}\left(q\right) \land \operatorname{V}\left(q\right) \le \operatorname{C}\left(e + 1, h\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggFirstQuery.first_query` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The broken child b has e eggs and the intact child a has e+1. Each has h drops left. Apply the subset bound to the complement of U(q) and to U(q) itself, then use the product formula.

**Theorem 1.4 (Divisibility at high volume).**

$$\forall d \in \mathbb{N},\; \forall n \in \mathbb{N},\; 0 < d \Rightarrow \left(\forall f \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \left(\forall i \in \operatorname{Fin}\left(d\right),\; \operatorname{f}\left(i\right) \le n\right) \Rightarrow \left(n \cdot (n - 1)^{d - 1} < P \Rightarrow \left(n^{2} \mid P \land \left(\forall p \in \mathbb{N},\; \operatorname{Prime}\left(p\right) \Rightarrow \left(n < p \Rightarrow \left(\neg p \mid P\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggFirstQuery.large_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P be the product of the lengths f(i). With at most one full side the product is at most n times (n−1) to the power d−1. Two full sides supply the square divisor. Every prime divisor divides some positive factor.

**Theorem 1.5 (Thirteen drops cannot suffice).**

$$\forall t \in \mathbb{N},\; \forall s \in \operatorname{EggStrategy}\left(G, 9, t\right),\; \left(\forall x \in \operatorname{Point}\left(G\right),\; \operatorname{prediction}\left(s, x\right) = x\right) \Rightarrow 14 \le t$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggFirstQuery.cube_six_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be the side-length function on Fin 5 with G(i) = 6 for every i. The grid has 7776 points. Although C(9,13) = 7814, the separate child capacities 3797 and 4017 force 3979 ≤ V(q) ≤ 4017. Only 3996 is divisible by 36 in that interval, and 3996 = 37 × 108. This gives the first-query obstruction of Research #361 used in the optimality argument of Research #525.

## References

- Truth anchor: `D5/S3/Observer/Budget/EggFirstQuery.cube_six_depth`
- Truth anchor: `D5/S3/Observer/Budget/EggFirstQuery.first_query`
- Truth anchor: `D5/S3/Observer/Budget/EggFirstQuery.large_box`
- Truth anchor: `D5/S3/Observer/Budget/EggFirstQuery.leaf_bound`
- Truth anchor: `D5/S3/Observer/Budget/EggFirstQuery.upperBox_card`
- Dependency: [D5/S3/Observer/Budget/CaoChenMillerEggDropRefutation](CaoChenMillerEggDropRefutation.md)
