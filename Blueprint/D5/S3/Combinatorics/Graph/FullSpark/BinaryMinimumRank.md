# The binary full-spark minimum rank

## Abstract

The attained minimum rank of exact graph-pattern full-spark matrices over the binary field.

**Definition 1.1 (Rank formula).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableEq}\left(V\right)], [\operatorname{DecidableRel}\left(G.Adj\right)], \operatorname{binaryMinimumRankFormula}\left(G\right) = \operatorname{ite}\left(G = \operatorname{Bot.bot}, 0, \operatorname{ite}\left(G = \operatorname{Top.top}, 1, \operatorname{ite}\left(\operatorname{rank}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right)\right) = \operatorname{card}\left(V\right) - 1, \operatorname{card}\left(V\right) - 1, \operatorname{card}\left(V\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binaryMinimumRankFormula` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formula first assigns zero to an edgeless graph. It assigns one to every other complete graph. For the remaining graphs it gives the vertex count minus one if the binary Laplacian has corank one, and the vertex count otherwise.

**Theorem 1.2 (Corank-one feasibility).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableEq}\left(V\right)], [\operatorname{DecidableRel}\left(G.Adj\right)], 0 < \operatorname{card}\left(V\right) \Rightarrow (\operatorname{card}\left(V\right) - 1 \in \operatorname{feasibleRanks}\left(G, \operatorname{ZMod}\left(2\right)\right) \Leftrightarrow \operatorname{rank}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right)\right) = \operatorname{card}\left(V\right) - 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binary_corank_one_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a graph with at least one vertex, a full-spark matrix of corank one has the all-ones vector in its kernel. The graph fixes all off-diagonal entries over the binary field, and the row sums then fix the diagonal to that of the Laplacian. Conversely, if the Laplacian has corank one, its kernel is spanned by the all-ones vector. Every proper subset of its columns is therefore independent.

**Theorem 1.3 (Exact attained minimum).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableEq}\left(V\right)], [\operatorname{DecidableRel}\left(G.Adj\right)], \operatorname{minimumRank}\left(G, \operatorname{ZMod}\left(2\right)\right) = \operatorname{binaryMinimumRankFormula}\left(G\right) \land \operatorname{IsLeast}\left(\operatorname{feasibleRanks}\left(G, \operatorname{ZMod}\left(2\right)\right), \operatorname{binaryMinimumRankFormula}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binary_minimum_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formula gives the least feasible rank of every finite simple graph, including rank zero for the empty vertex type.

Rank zero forces an edgeless graph and is attained by the zero matrix. Rank one forces every column to be the same nonzero column. Symmetry of the off-diagonal pattern then forces a complete graph, for which the all-ones matrix attains rank one when there is at least one vertex.

If a binary full-spark matrix has rank at least two, each set of rank plus one columns has a dependence whose coefficients are all one. If there were at least rank plus two columns, two such sets differing by one column would give a dependence on two columns, contradicting full spark. The only remaining candidate ranks are therefore the vertex count minus one and the vertex count. The first is decided by the Laplacian. To attain full rank, complete the diagonal recursively so that a principal minor is nonsingular. The two choices for the remaining diagonal entry give determinants differing by that minor, so one is nonzero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binaryMinimumRankFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binary_corank_one_feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.binary_minimum_rank_eq`
- Dependency: [D5/S3/Combinatorics/Graph/FullSpark/MinimumRank](MinimumRank.md)
