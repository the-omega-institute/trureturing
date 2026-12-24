# Ordered Probes for Cooperative Fill

## Abstract

Nonnegative probes ordered by margin gap attain the exact cooperative fill score.

**Theorem 1.1 (A probe ordered by the coarse margin gaps attains the grid optimum).**

$$\begin{aligned}\forall d \in \mathbb{N}, \forall L, U \in \mathbb{N}^{d}, \forall D, r \in \mathbb{N},\\k \le D \land \operatorname{Nonempty}\left(A\right) \Rightarrow \forall e \in \operatorname{Enum}\left(B\right), \operatorname{GapOrdered}\left(e\right) \Rightarrow\\\exists t: B \to \operatorname{Fin}\left(r+1\right), (\forall i \in B, 0 \le \operatorname{Y}\left(t, i\right)) \land \operatorname{Ordered}\left(t, e\right) \land \operatorname{M}\left(t\right) = \operatorname{P}\left(r\right)\\\land (\forall n \in \mathbb{N}, \operatorname{Fill}\left(L, U, r+1, D, n\right) \Leftrightarrow 2(r+1)D+\operatorname{M}\left(t\right) \le 2n+kr)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OrderedFillProbe.ordered_fill_probe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The natural margins L and U specify a fixed wall-free rectangle with whole source blocks. The set B contains the k bilateral axes. The nearest coarse distance is D, and A is the family of signs feasible at that distance. An enumeration e in Enum(B) is a bijection from the k ordered positions onto B. GapOrdered(e) means the absolute differences between the left and right margins are nondecreasing along e.

A probe t assigns an index from zero through the radius r to each bilateral axis. The score coordinate Y(t,i) equals r minus twice the index if the right margin is at least the left margin. Otherwise it equals twice the index minus r. In the normalized sign family, the positive sign selects the larger margin, with ties selecting the right margin. Ordered(t,e) means the score coordinates are nondecreasing along e. The minimum dot product against feasible signs is M(t), and the full parity-grid maximum of M is P(r). Fill means that there exists an admissible set of whole source blocks within the rectangle whose nearest coarse distance to the target is exactly D and which fills the target by tick n at width r plus one.

After orienting the coordinates, twice the selected total capacity is the sum of a constant and the sign dot product with the nonnegative margin gaps. The constant uses the sum of the margins on each bilateral axis and twice the available margin on each other axis. Reorienting the probes and signs together preserves their pairings.

Reflect a negative probe coordinate. If an adversarial sign has a negative entry there, replacing that entry by a positive one preserves feasibility and matches the reflected score. For the other sign the score increases. When two probe coordinates are out of order, exchanging them uses the same comparison. An adversarial sign that loses from the exchange can move its positive entry to the later axis, whose gap is at least as large, and stay feasible. Among score maximizers choose one maximizing the sum of coordinates with strictly increasing positive position weights. Any negative entry or inversion would raise that sum at the same optimal score. The resulting probe therefore suffices in the exact timing inequality at that radius. The conclusion allows tied gaps and applies with or without a complementary pair of feasible signs.

The parity-grid timing model is given in Geometric Intuition of Quantum Computing, section 38.48.2. https://github.com/the-omega-institute/trureturing-books/blob/64adbb6cf6bda61b2a77329a9a2a2730b46c6d2f/books/quantum-geometry/en/ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md#L60

Hastad, On the Size of Weights for Threshold Gates, section 1, defines signed weighted threshold inputs. Einy and Haimanko, Large Player Classes and Approximately Weighted Voting, section 2.1, Definition 1, define individual desirability by feasible replacements. https://www.csc.kth.se/~johanh/threshweights.pdf https://arxiv.org/abs/2610.08968v2

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OrderedFillProbe.ordered_fill_probe`
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](FillTimePeriodicity.md)
