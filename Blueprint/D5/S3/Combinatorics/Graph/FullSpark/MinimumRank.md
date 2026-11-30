# The full-spark minimum rank

## Abstract

The attained minimum rank of exact graph-pattern full-spark matrices over infinite fields.

**Definition 1.1 (Feasible ranks).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (K : Type), [\operatorname{Field}\left(K\right)], \operatorname{feasibleRanks}\left(G, K\right) = \{r : \mathbb{N} \mid \exists (A : \operatorname{Matrix}\left(V, V, K\right)), \operatorname{HasGraphPattern}\left(G, K, A\right) \land \left(\operatorname{IsFullSpark}\left(K, A\right) \land \operatorname{rank}\left(A\right) = r\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.feasibleRanks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The feasible ranks are realized by full-spark matrices with the given exact off-diagonal graph pattern.

**Definition 1.2 (Admissible nullities).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \operatorname{admissibleNullities}\left(G\right) = \operatorname{Finset.filter}\left((\lambda (k : \mathbb{N}) \mapsto (\forall (v : V), k \le \operatorname{degree}\left(G, v\right)) \land \operatorname{BlockInequalities}\left(G, k\right)), \operatorname{Finset.range}\left(\operatorname{Fintype.card}\left(V\right) + 1\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.admissibleNullities` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An admissible nullity is a natural number at most the vertex count that is also at most every vertex degree and satisfies the disjoint-block inequalities.

**Definition 1.3 (Largest admissible nullity).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \operatorname{maximumNullity}\left(G\right) = \operatorname{Finset.sup}\left(\operatorname{admissibleNullities}\left(G\right), id\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.maximumNullity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The largest admissible nullity exists because zero is admissible and the candidate set is finite.

**Definition 1.4 (Rank formula).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \operatorname{minimumRankFormula}\left(G\right) = \operatorname{ite}\left(G = \operatorname{Bot.bot}, 0, \operatorname{Fintype.card}\left(V\right) - \operatorname{maximumNullity}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimumRankFormula` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formula gives zero for an edgeless graph. Otherwise it subtracts the largest admissible nullity from the vertex count.

**Definition 1.5 (Full-spark minimum rank).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (K : Type), [\operatorname{Field}\left(K\right)], \operatorname{minimumRank}\left(G, K\right) = \operatorname{sInf}\left(\operatorname{feasibleRanks}\left(G, K\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimumRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The minimum rank is the infimum of the feasible ranks.

**Theorem 1.6 (Exact attained minimum).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (K : Type), [\operatorname{Field}\left(K\right)], [\operatorname{Infinite}\left(K\right)], \operatorname{minimumRank}\left(G, K\right) = \operatorname{minimumRankFormula}\left(G\right) \land \operatorname{IsLeast}\left(\operatorname{feasibleRanks}\left(G, K\right), \operatorname{minimumRankFormula}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimum_rank_eq` (`✓ std3`). ∎

*Resolves.* `Problems/deaett-furst-hutchens-mitchell-full-spark-minimum-rank` (proved) by `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimum_rank_eq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"deaett-furst-hutchens-mitchell-full-spark-minimum-rank","declaration_gid":"D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimum_rank_eq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

For every finite simple graph and every infinite field, the formula is a feasible rank and is at most every other feasible rank.

In an edgeless graph the zero matrix attains rank zero. If there is an edge, a matching matrix has a nonzero entry and positive rank. The largest admissible nullity is less than the vertex count by the degree bound. The positive-rank criterion both realizes the proposed minimum and bounds the nullity of every feasible matrix above by the largest admissible nullity.

If the graph has both an edge and an isolated vertex, the degree bound at that vertex forces the largest admissible nullity to be zero. The attained minimum is then the vertex count, which is also an upper bound on matrix rank. Every feasible matrix therefore has full rank.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.admissibleNullities`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.feasibleRanks`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.maximumNullity`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimumRank`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimumRankFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimum_rank_eq`
- Dependency: [D5/S3/Combinatorics/Graph/FullSpark/PatternRealization](PatternRealization.md)
