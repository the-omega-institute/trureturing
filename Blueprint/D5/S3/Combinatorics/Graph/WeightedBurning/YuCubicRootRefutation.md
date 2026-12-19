# Graph burning at cubic-root delay growth

## Abstract

For every integer q ≥ 2, the two-arm tree with q² core vertices and arms of length q has uniform delay W = 2q + 1 and order n = q²W. It satisfies W < 2∛n, and its weighted burning number exceeds the ceiling ⌈√(nW)⌉ = qW.

**Definition 1.1 (The cubic-root growth assertion).**

$$\operatorname{claim} \Leftrightarrow (\forall C \in \operatorname{Real},\; 0 < C \Rightarrow \left(\exists N \in \operatorname{Nat},\; \forall V \in \operatorname{Type},\; [\operatorname{Fintype}\left(V\right)] \forall W \in \operatorname{Nat},\; N \le \operatorname{card}\left(V\right) \Rightarrow \left(0 < W \Rightarrow \left(W \le C \cdot \operatorname{cbrt}\left(\operatorname{card}\left(V\right)\right) \Rightarrow \left(\forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall h \in \operatorname{Connected}\left(G\right),\; \operatorname{burningNumber}\left(h, W\right) \le \operatorname{ceil}\left(\operatorname{sqrt}\left(\operatorname{card}\left(V\right) \cdot W\right)\right)\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim` (`✓ std3`).

*Citation.* Tianxing Yu (2026). *Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds*. URL: <https://arxiv.org/abs/2612.24508v1>.

*Commentary.*

Question 5.2 asks whether the ceiling bound from Conjecture 1.1 holds whenever the maximum delay is of cubic-root order or smaller. The assertion here is its eventual upper bound on the uniform positive integer delay subclass. The order is card(V), and SimpleGraph(V) gives the finite simple graph on V. The argument h certifies connectedness for the minimum legal completion round burningNumber(h,W).

**Theorem 1.2 (An unbounded family of two-arm trees).**

$$\forall q \in \operatorname{Nat},\; 2 \le q \Rightarrow \left(\exists G \in \operatorname{SimpleGraph}\left(\operatorname{Vertex}\left(q^{2}, q\right)\right),\; \exists h \in \operatorname{IsTree}\left(G\right),\; \operatorname{card}\left(\operatorname{Vertex}\left(q^{2}, q\right)\right) = \operatorname{order}\left(q\right) \land \left(0 < \operatorname{delay}\left(q\right) \land \left(\operatorname{delay}\left(q\right) < 2 \cdot \operatorname{cbrt}\left(\operatorname{order}\left(q\right)\right) \land \left(\operatorname{ceil}\left(\operatorname{sqrt}\left(\operatorname{order}\left(q\right) \cdot \operatorname{delay}\left(q\right)\right)\right) = q \cdot \operatorname{delay}\left(q\right) \land q \cdot \operatorname{delay}\left(q\right) < \operatorname{burningNumber}\left(\operatorname{connected}\left(h\right), \operatorname{delay}\left(q\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.cubicRoot_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tianxing Yu (2026). *Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds*. URL: <https://arxiv.org/abs/2612.24508v1>.

*Acknowledgement.* Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani (2026). *Vertex-Weighted Graph Burning: Bounds and Algorithms*. URL: <https://arxiv.org/abs/2612.02839v1>.

*Commentary.*

Vertex(s,q) is the product of the core index set of size s and the disjoint choice of a core vertex or a leg and depth. The parameters order(q) and delay(q) are q squared times (2q+1) and 2q+1 respectively. The certificate h gives the tree property and connected(h) extracts its connectedness proof.

Yu builds a core path with two pendant paths of length q at each core vertex. The last two vertices of each arm are marked. A radius-zero ball contains at most one marked vertex. A ball of radius at most q minus one centered at a core vertex can reach at most the nearer marked vertex on either of its two arms. A ball of that radius centered off the core meets marked vertices only on its own arm.

Under the uniform specialization of the vertex-weighted process, a vertex first active in round r transmits in round r+W. A source is chosen from vertices inactive at the start of the round, with at most one choice. Completion requires every vertex to be active. A walk of length d from a source selected in round i can reach its endpoint by round i+Wd. At deadline qW there are W rounds with radius zero and (q−1)W earlier rounds with radius at most q−1.

For W=2q+1 and s=q squared, the source balls cover at most 4q squared minus one marked vertices out of 4q squared. The product of the order and delay is exactly the square of qW. The inequality W squared < 8q squared places W below twice the cubic root of the order.

**Theorem 1.3 (Refutation of the growth clause of Question 5.2).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/yu-2026-weighted-graph-burning-cubic-root` (refuted) by `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yu-2026-weighted-graph-burning-cubic-root","declaration_gid":"D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tianxing Yu (2026). *Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds*. URL: <https://arxiv.org/abs/2612.24508v1>.

*Acknowledgement.* Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani (2026). *Vertex-Weighted Graph Burning: Bounds and Algorithms*. URL: <https://arxiv.org/abs/2612.02839v1>.

*Commentary.*

The positive constant C=2 works for the delay bound of every member of the family. Its order tends to infinity, so for each proposed threshold N there is a tree above that threshold whose minimum completion round exceeds the ceiling. The fixed-delay questions for 2, 3 and 4 remain separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.cubicRoot_counterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result`
