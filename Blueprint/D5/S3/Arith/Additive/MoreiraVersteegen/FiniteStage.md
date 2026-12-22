# Simultaneous finite translate hitting

## Abstract

A finite family of translates can be hit with prescribed positive cell quotas.

**Definition 1.1 (Aligned cells).**

$$\forall L \in \mathbb{N},\; \forall j \in \mathbb{N},\; \operatorname{cell}\left(L, j\right) = \operatorname{Ico}\left(j \cdot L, (j + 1) \cdot L\right)$$

*Formalization.* `D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cell j contains the integers from jL through (j+1)L−1. Its cardinality is L.

**Theorem 1.2 (Exact quotas and hits for every contained translate).**

$$\forall L \in \mathbb{N},\; \forall k \in \mathbb{N},\; (2 \le L \land \left(0 < k \land \operatorname{exp}\left(1\right) \cdot (1 - \frac{1}{L})^{k} \cdot (L \cdot k^{2} + 1) \le 1\right)) \Rightarrow (\forall J \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall B \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{card}\left(B\right) = k \Rightarrow (\forall r \in \mathbb{N} \to \mathbb{N},\; (\forall j \in \mathbb{N},\; j \in J \Rightarrow \left(1 \le \operatorname{r}\left(j\right) \land \operatorname{r}\left(j\right) \le L\right)) \Rightarrow (\exists D \in \operatorname{Finset}\left(\mathbb{N}\right),\; D \subseteq \operatorname{cellUnion}\left(L, J\right) \land \left((\forall j \in \mathbb{N},\; j \in J \Rightarrow \operatorname{card}\left(\operatorname{inter}\left(D, \operatorname{cell}\left(L, j\right)\right)\right) = \operatorname{r}\left(j\right)) \land (\forall c \in \mathbb{N},\; \operatorname{T}\left(B, c\right) \subseteq \operatorname{cellUnion}\left(L, J\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{inter}\left(D, \operatorname{T}\left(B, c\right)\right)\right))\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.finite_cell_translates_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* ATLAS contributors; AutoformBot (2026). *ATLAS finite symmetric Lovasz local lemma*. URL: <https://github.com/facebookresearch/atlas-lean/blob/0b121a198307b6153181f5a1d9145dcda2f7bfee/MathlibExt/Probability/Combinatorics/LovaszLocalLemma.lean>.

*Commentary.*

Let cellUnion(L,J) be the union of the cells indexed by the arbitrary finite set J, and T(B,c) the image of B under b ↦ b+c for a nonnegative shift c. The numerical criterion is a real inequality. Choose one point independently and uniformly in each cell of J. For every translate contained in the union, its miss event consists of all tuples avoiding that translate. There are finitely many candidate shifts because the image of one fixed member of B must lie in the finite union.

If a translate has s_j points in cell j, its miss probability is the product of 1−s_j/L. Bernoulli's inequality bounds each factor by (1−1/L) raised to s_j, and the exponents sum to k. Join distinct shifts whose translates share a cell. Each cell meets at most Lk shifts because a hit at y in the cell from b in B determines c = y−b. A translate meets at most k cells, giving maximum degree at most Lk².

A conjunction of nonneighbor miss events imposes no constraint on the cells used by the given event. Product cardinality gives joint independence from each such conjunction. The finite symmetric Lovász local lemma gives a tuple hitting every contained translate. Enlarge its chosen point in each cell to exactly r(j) points. The cells are disjoint, and every initial hit survives enlargement. With no candidate shifts, any choice of tuple suffices.

## References

- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.cell`
- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.finite_cell_translates_hit`
- Dependency: [D5/S3/Combinatorics/Probability/FiniteLovaszLocalLemma](../../../Combinatorics/Probability/FiniteLovaszLocalLemma.md)
