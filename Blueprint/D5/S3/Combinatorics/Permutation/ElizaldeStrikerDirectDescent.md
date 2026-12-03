# Descent positions under a change of natural labeling

## Abstract

A direct bijection transports descent positions between natural labelings.

Ext(P, ord, n) is the type of order-preserving bijections from P with partial order ord to the chain of n positions. A natural labeling is a chosen linear extension. Des(u, t) is the set of positions where the label read under u exceeds the following label in the order specified by t. Lean counts positions from zero, so adding one recovers the paper's indices. F(u, v) is the equivalence on Ext(P, ord, n) constructed from u and v.

**Theorem 1.1 (Direct descent transport).**

$$\forall P \in \mathrm{Type}, ord \in PartialOrder\left(P\right), n \in \mathbb{N}, u \in Ext\left(P, ord, n\right), v \in Ext\left(P, ord, n\right), t \in Ext\left(P, ord, n\right),\; Des\left(v, F\left(u, v\right)\left(t\right)\right) = Des\left(u, t\right) \land (n \le 1 \Rightarrow F\left(u, v\right) = id\left(Ext\left(P, ord, n\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.direct_transport` (`✓ std3`). ∎

*Resolves.* `Problems/elizalde-striker-2026-direct-descent-problem-5-2` (proved) by `D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.direct_transport`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"elizalde-striker-2026-direct-descent-problem-5-2","declaration_gid":"D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.direct_transport","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sergi Elizalde; Jessica Striker (2026). *Rowmotion on standard Young tableaux via chutes and ladders*. DOI: [10.48550/arXiv.2611.41758](https://doi.org/10.48550/arXiv.2611.41758). URL: <https://arxiv.org/pdf/2611.41758v1#page=25>.

*Commentary.*

The bijection F takes two natural labelings u and v as parameters. Scan the target order v from left to right. Move each next element left to its target position by adjacent crossings. Each crossed pair appears in opposite orders in the current and target labelings, so its elements are incomparable.

At each crossing, exchange the two elements of the input extension if they occur consecutively there. In that case swapping both the labels and their positions preserves the entire reading word. If the elements are separated in the extension, no adjacent comparison compares them to each other. Their consecutive labels have the same order relation to any third label, so every descent position is preserved in this case as well.

Each exchange is an involution. The inverse of F applies the same exchanges in reverse order. An empty or singleton poset permits no crossing, so F is the identity. Equality of descent-position sets gives equality of their cardinalities as asked in Problem 5.2.

Stanley's P-partition theory gives descent-count equidistribution, and Gessel's quasisymmetric functions give the set-valued equidistribution. Elizalde's Proposition 7.2 gives a bijection by recursive correction over proper subsets of the descent set. Here the sequence of operations depends only on the two labelings, and each operation transports the descent set.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.direct_transport`
