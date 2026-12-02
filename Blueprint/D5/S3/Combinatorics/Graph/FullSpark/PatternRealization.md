# Full-spark matrix realization

## Abstract

Positive-rank full-spark graph-pattern feasibility over an infinite field.

**Definition 1.1 (Exact graph pattern).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (K : Type), [\operatorname{Field}\left(K\right)], \forall (A : \operatorname{Matrix}\left(V, V, K\right)), \operatorname{HasGraphPattern}\left(G, K, A\right) \Leftrightarrow (\forall (i : V), \forall (j : V), i \ne j \Rightarrow (A\left(i, j\right) \ne 0 \Leftrightarrow \operatorname{Adj}\left(G, i, j\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.HasGraphPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An off-diagonal matrix entry is nonzero exactly when its two indices are adjacent. The diagonal is free.

**Definition 1.2 (Full spark).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (K : Type), [\operatorname{Field}\left(K\right)], \forall (A : \operatorname{Matrix}\left(V, V, K\right)), \operatorname{IsFullSpark}\left(K, A\right) \Leftrightarrow (\forall (C : \operatorname{Finset}\left(V\right)), \operatorname{Finset.card}\left(C\right) = \operatorname{rank}\left(A\right) \Rightarrow \operatorname{LinearIndependent}\left(K, (\lambda (j : C) \mapsto \operatorname{Matrix.col}\left(A, \operatorname{val}\left(j\right)\right))\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.IsFullSpark` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every set of columns of size equal to the matrix rank is linearly independent over the scalar field.

**Theorem 1.3 (Feasible positive ranks).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (K : Type), [\operatorname{Field}\left(K\right)], [\operatorname{Infinite}\left(K\right)], \forall (r : \mathbb{N}), \left(0 < r \land r \le \operatorname{Fintype.card}\left(V\right)\right) \Rightarrow \left((\exists (A : \operatorname{Matrix}\left(V, V, K\right)), \operatorname{HasGraphPattern}\left(G, K, A\right) \land \left(\operatorname{IsFullSpark}\left(K, A\right) \land \operatorname{rank}\left(A\right) = r\right)) \Leftrightarrow \left((\forall (v : V), \operatorname{Fintype.card}\left(V\right) - r \le \operatorname{degree}\left(G, v\right)) \land \operatorname{BlockInequalities}\left(G, \operatorname{Fintype.card}\left(V\right) - r\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.exists_full_spark_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shachar Lovett (2018). *MDS matrices over small fields: A proof of the GM-MDS conjecture*. DOI: [10.48550/arXiv.1803.02523](https://doi.org/10.48550/arXiv.1803.02523). URL: <https://arxiv.org/abs/1803.02523v2>.

*Commentary.*

Let G be a finite simple graph of order n and K an infinite field. For a positive integer r at most n, put k equal to n−r. An exact graph-pattern full-spark matrix of rank r exists exactly when each vertex has degree at least k and all disjoint-block inequalities hold.

For necessity, restriction of the row space onto any at most r columns is surjective. An independent family of selected rows vanishes simultaneously off its closed neighborhood. Rank–nullity applied to projection onto these common zero coordinates, or to an r-element subset of them, gives the required neighborhood surplus. Every row is nonzero because full spark makes every column nonzero and the off-diagonal support is symmetric. Applying the same bound to every individual row gives the global degree condition.

For sufficiency, the block criterion gives r admissible rows. In any r-column restriction, Hall's theorem matches all rows to permitted columns. Specializing the corresponding independent entry variables to a permutation matrix proves that the symbolic minor is nonzero. The product of all these minors and the permitted entry variables has a nonzero evaluation over the infinite field.

Each other row has at most r−1 forbidden coordinates. For each permitted coordinate there is a row-space vector zero on the forbidden coordinates and equal to one at that coordinate, by surjectivity onto a set of r columns. Avoiding finitely many proper coordinate kernels makes every permitted entry nonzero at once. Keep the selected rows and extend by these new rows in their span.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.HasGraphPattern`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.IsFullSpark`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.exists_full_spark_iff`
- Dependency: [D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion](BlockCriterion.md)
