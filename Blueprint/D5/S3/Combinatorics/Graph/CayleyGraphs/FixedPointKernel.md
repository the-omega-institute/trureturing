# A Cayley adjacency kernel from unique fixed points

## Abstract

For a doubly transitive action of G on a finite set of at least two points, a finite connection set in G × G gives a nonzero outgoing Cayley adjacency kernel if it is invariant under diagonal conjugation and the first coordinate of each connection fixes exactly one point.

**Definition 1.1 (Outgoing adjacency).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] \forall C \in \operatorname{Set}\left(G \times G\right),\; [\operatorname{Finite}\left(C\right)] \forall f \in G \times G \to \mathbb{C},\; \forall u \in G \times G,\; \operatorname{adjacency}\left(C, f, u\right) = \sum_{c:C} \operatorname{f}\left(\operatorname{mul}\left(c, u\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel.adjacency` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum ranges over the subtype of the finite set C. Each element c contributes f(cu) at vertex u exactly once.

**Theorem 1.2 (A nonzero kernel vector).**

$$\forall G \in Type,\; \forall X \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{MulAction}\left(G, X\right)] [\operatorname{Fintype}\left(X\right)] [\operatorname{Nontrivial}\left(X\right)] [\operatorname{IsMultiplyPretransitive}\left(G, X, 2\right)] \forall C \in \operatorname{Set}\left(G \times G\right),\; [\operatorname{Finite}\left(C\right)] (\forall g \in G,\; \forall c \in G \times G,\; c \in C \Leftrightarrow \operatorname{conj}\left((g,g), c\right) \in C) \Rightarrow (\forall c \in C,\; \exists! x:X, \operatorname{smul}\left(\operatorname{fst}\left(\operatorname{val}\left(c\right)\right), x\right) = x) \Rightarrow \exists f \in G \times G \to \mathbb{C},\; f \neq 0 \land (\forall u \in G \times G,\; \operatorname{adjacency}\left(C, f, u\right) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel.cayleyKernel_of_uniqueFixedPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G act doubly transitively on a finite type X with at least two elements. The connection set C is a finite subset of G × G, stable under conjugation by (g,g) for every g in G. Every first coordinate of a connection fixes exactly one point of X.

For x and y in X, count the connections c for which the action of the first component sends x to y. Conjugation stability and double transitivity make the diagonal entries equal and the off-diagonal entries equal. The trace is |C| because each summand fixes one point, and each row also sums to |C|. Since |X| exceeds one, these equalities force every entry to have the same value.

Fix distinct a and b in X. Pull back the difference of their point indicators along the orbit map u ↦ u₁ • a. At the identity it takes the value 1. At every vertex its outgoing sum is the difference of two equal entries of the count matrix.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel.adjacency`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel.cayleyKernel_of_uniqueFixedPoint`
