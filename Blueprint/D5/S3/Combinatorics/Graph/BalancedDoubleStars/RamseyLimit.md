# The balanced double-star Ramsey limit

## Abstract

The normalized three-color Ramsey numbers of balanced double stars omitting a color converge.

**Definition 1.1 (Available leaves).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \forall x \in V,\; \forall y \in V,\; (\operatorname{availableLeaves}\left(G, x, y\right) : \operatorname{Finset}\left(V\right)) = \operatorname{erase}\left(\operatorname{neighborFinset}\left(G, x\right), y\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.availableLeaves` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

In a finite simple graph, take the neighbor set of the first center and erase the opposite center. Looplessness already excludes the first center. Fintype enumerates the vertices, decidable adjacency selects the neighbors, and decidable vertex equality lets us erase the opposite center.

**Theorem 1.2 (The leaf criterion for any host order).**

$$\forall a \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \operatorname{HasCopy}\left(a, chi\right) \Leftrightarrow \left(\exists c \in \operatorname{Fin}\left(3\right),\; \exists x \in \operatorname{Fin}\left(n\right),\; \exists y \in \operatorname{Fin}\left(n\right),\; \operatorname{Adj}\left(\operatorname{complement}\left(\operatorname{labelGraph}\left(chi, c\right)\right), x, y\right) \land \left(a \le \operatorname{card}\left(\operatorname{availableLeaves}\left(\operatorname{complement}\left(\operatorname{labelGraph}\left(chi, c\right)\right), x, y\right)\right) \land \left(a \le \operatorname{card}\left(\operatorname{availableLeaves}\left(\operatorname{complement}\left(\operatorname{labelGraph}\left(chi, c\right)\right), y, x\right)\right) \land 2 \cdot a \le \operatorname{card}\left(\operatorname{availableLeaves}\left(\operatorname{complement}\left(\operatorname{labelGraph}\left(chi, c\right)\right), x, y\right) \cup \operatorname{availableLeaves}\left(\operatorname{complement}\left(\operatorname{labelGraph}\left(chi, c\right)\right), y, x\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.hasCopy_iff_leaf_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For an eligible center edge the two available leaf sets must each have at least a vertices, and their union must have at least 2a. To choose the first a leaves, use as many vertices outside the second set as possible. The union bound then leaves at least a choices for the second set. Inject the centers and the two disjoint leaf sets into the host to obtain an ordinary copy. In a three-colored complete host with a positive balanced leaf count a and n at least 2a+2, these are the conditions of Khamseh–Safareh, Lemma 2.2, expressed using available leaves. Here the host order and leaf count are arbitrary natural numbers.

**Definition 1.3 (The Ramsey threshold).**

$$\forall a \in \mathbb{N},\; R\left(a\right) = \operatorname{min}\left(\{n \mid \forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \operatorname{HasCopy}\left(a, chi\right)\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

R(a) is the least complete host order at which every three-coloring contains an ordinary D(a,a) with a common omitted color on the center and pendant edges.

**Theorem 1.4 (Finiteness via a dense complement).**

$$\forall a \in \mathbb{N},\; R\left(a\right) \le 3 \cdot a + 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_le_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

At order 3a+2 each host edge belongs to two of the three omitted-color graphs. One therefore has more than a times the host order in edges. Delete vertices of current degree at most a, retaining this strict inequality with the current order. The remaining graph has minimum degree at least a+1 and some vertex of degree at least 2a+1. That vertex and any neighbor pass the leaf criterion. Khamseh–Safareh, Corollary 3.2, gives this bound for at least three colors and positive a. The three-color pruning proof also covers a = 0.

**Theorem 1.5 (The forcing orders).**

$$\forall a \in \mathbb{N},\; \forall n \in \mathbb{N},\; R\left(a\right) \le n \Leftrightarrow \left(\forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \operatorname{HasCopy}\left(a, chi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_le_iff_forces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Restriction to the first R(a) vertices transports a copy back to every larger complete host. Leastness gives the converse.

**Theorem 1.6 (The spanning lower bound).**

$$\forall a \in \mathbb{N},\; 2 \cdot a + 2 \le R\left(a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.spanning_order_le_ramsey` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The tree has 2a+2 distinct vertices, so its vertex set cannot embed into a host of order 2a+1.

**Theorem 1.7 (Monotonicity in the leaf count).**

$$\operatorname{Monotone}\left(R\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

A copy with more leaves on both sides supplies the required copy by trimming each side to the smaller leaf count.

**Theorem 1.8 (Full-clone inequality).**

$$\forall a \in \mathbb{N},\; \forall q \in \mathbb{N},\; 0 < q \Rightarrow q \cdot \left(R\left(a\right) - 1\right) + 1 \le R\left(q \cdot \left(a + 1\right) - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_clone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Take a coloring avoiding the tree at order R(a)-1. In an omitted-color graph, all neighbors of a vertex of degree at least 2a+1 have degree at most a. If a high vertex exists, the host has at least 2a+2 vertices, so the low-degree sets of distinct colors are disjoint. Two colors with high vertices would require at least 4a+2 low vertices, exceeding the host order. Use the unique high-degree color, if present, for edges within each clone class. The original colors determine all other edges. A pair in one class either uses the omitted color on its center edge or has too few leaves in its union. For distinct classes, a failed base leaf count remains too small after multiplying by q and adding the available vertices in the two center classes.

**Theorem 1.9 (Convergence to the shifted supremum).**

$$\operatorname{Tendsto}\left((\lambda a: \mathbb{N} \mapsto \frac{(R\left(a\right) : \mathbb{R})}{(a : \mathbb{R})}), atTop, \operatorname{nhds}\left(\operatorname{sup}\left(\{\frac{((R\left((m - 1 : \mathbb{N})\right) - 1 : \mathbb{N}) : \mathbb{R})}{(m : \mathbb{R})} \mid m \in \mathbb{N}, 2 \le m\}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_ratio_tendsto` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-2026-problem-9-2-limit-existence` (proved) by `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_ratio_tendsto`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-2026-problem-9-2-limit-existence","declaration_gid":"D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_ratio_tendsto","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For natural m at least two, set A(m) = R(m-1)-1 using natural subtraction. The ratios are real, with subtraction performed before coercion. The clone inequality gives A(qm) at least q A(m), and monotonicity allows q to be the quotient of n by m. For fixed m the remainder contributes a vanishing relative error to the lower bound on A(n)/n. The supremum bounds every term above, while any strict lower test value lies below some A(m)/m and hence eventually below A(n)/n. The shift and the two unit corrections preserve the limit for R(a)/a.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.availableLeaves`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.hasCopy_iff_leaf_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_clone`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_le_iff_forces`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_le_linear`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_mono`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_ratio_tendsto`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.spanning_order_le_ramsey`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound](BlowupLowerBound.md)
