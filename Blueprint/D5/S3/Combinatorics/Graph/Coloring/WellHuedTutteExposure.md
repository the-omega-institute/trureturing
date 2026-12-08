# Tutte deletion and simultaneous exposure

## Abstract

A tight odd-component count gives a common matching barrier under simultaneous exposure.

**Theorem 1.1 (Counting matched vertices).**

$$\forall V \in Type,\; \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall M \in \operatorname{Subgraph}\left(H\right),\; [\operatorname{Finite}\left(\operatorname{verts}\left(M\right)\right)] (\operatorname{IsMatching}\left(M\right)) \Rightarrow (\operatorname{ncard}\left(\operatorname{verts}\left(M\right)\right) = 2 \cdot \operatorname{ncard}\left(\operatorname{edgeSet}\left(M\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.matching_verts_ncard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every vertex of the matching has degree one. Summing degrees on its finite vertex set gives twice the number of edges.

**Theorem 1.2 (A deletion set attaining the odd-component bound).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; \forall M \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(M\right)) \Rightarrow ((\operatorname{ncard}\left(\operatorname{edgeSet}\left(M\right)\right) = k) \Rightarrow ((\forall N \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(N\right)) \Rightarrow (\operatorname{ncard}\left(\operatorname{edgeSet}\left(N\right)\right) \le k)) \Rightarrow (\exists A \in \operatorname{Set}\left(V\right),\; \operatorname{ncard}\left(\operatorname{oddComponents}\left(\operatorname{coe}\left(\operatorname{deleteVerts}\left(\operatorname{topSubgraph}\left(H\right), A\right)\right)\right)\right) = \operatorname{ncard}\left(A\right) + (\operatorname{card}\left(V\right) - 2 \cdot k))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.exists_tight_odd_components` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When a maximum matching leaves d < 2 exposed vertices, take A empty. The matching bounds the number of odd components by d, and parity forces equality. For d ≥ 2, adjoin d − 2 universal vertices. A perfect matching would leave more than k original edges, so Mathlib's Tutte theorem gives a violating deletion. The violation forces all added vertices into the deletion. Parity raises the strict count to |A| + d, and accounting with the original matching gives the opposite inequality.

**Definition 1.3 (Exposure in every eligible small set).**

$$\forall V \in Type,\; \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; \forall r \in Nat,\; (\operatorname{SimultaneousExposure}\left(H, k, r\right)) \Leftrightarrow (\forall T \in \operatorname{Set}\left(V\right),\; (\operatorname{ncard}\left(T\right) = r + 1) \Rightarrow ((\exists M \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(M\right)) \land ((\operatorname{subset}\left(\operatorname{verts}\left(M\right), \operatorname{compl}\left(T\right)\right)) \land (k \le \operatorname{ncard}\left(\operatorname{edgeSet}\left(M\right)\right) + 1))) \Rightarrow (\exists N \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(N\right)) \land ((\operatorname{ncard}\left(\operatorname{edgeSet}\left(N\right)\right) = k) \land (r \le \operatorname{ncard}\left(\operatorname{diff}\left(T, \operatorname{verts}\left(N\right)\right)\right))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.SimultaneousExposure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each set T of size r + 1, the condition applies if a matching supported outside T has an edge count e with k ≤ e + 1. It requires a size-k matching leaving at least r vertices of T unmatched.

**Theorem 1.4 (A common barrier with an independent complement).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; \forall M \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(M\right)) \Rightarrow ((\operatorname{ncard}\left(\operatorname{edgeSet}\left(M\right)\right) = k) \Rightarrow ((\forall N \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(N\right)) \Rightarrow (\operatorname{ncard}\left(\operatorname{edgeSet}\left(N\right)\right) \le k)) \Rightarrow ((2 \le \operatorname{card}\left(V\right) - 2 \cdot k) \Rightarrow ((\operatorname{SimultaneousExposure}\left(H, k, 2\right)) \Rightarrow (\exists A \in \operatorname{Set}\left(V\right),\; (\operatorname{ncard}\left(A\right) = k) \land ((\operatorname{IsIndepSet}\left(H, \operatorname{compl}\left(A\right)\right)) \land (\forall N \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(N\right)) \Rightarrow ((\operatorname{ncard}\left(\operatorname{edgeSet}\left(N\right)\right) = k) \Rightarrow ((\operatorname{subset}\left(A, \operatorname{verts}\left(N\right)\right)) \land (\forall x \in V,\; \forall y \in V,\; (\operatorname{Adj}\left(N, x, y\right)) \Rightarrow ((\operatorname{mem}\left(x, A\right)) \Leftrightarrow (\operatorname{mem}\left(y, \operatorname{compl}\left(A\right)\right)))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.exists_barrier_of_exposure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At equality each odd component has exactly one vertex exposed or matched to the deletion set. Even components are matched internally. Triple exposure implies pair exposure when the order is at least 2k + 1. A matching of size k outside the pair already witnesses pair exposure. A matching of size k − 1 leaves a vertex outside both its support and the pair. Adjoining that vertex allows the triple test, which exposes at least one vertex of the pair. The two tests exclude an internal matched edge in an even component and an internal matched edge paired with an exceptional vertex in an odd component. The remaining components are singletons. The same tight count applies to each size-k matching, giving coverage and crossing.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.SimultaneousExposure`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.exists_barrier_of_exposure`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.exists_tight_odd_components`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.matching_verts_ncard`
