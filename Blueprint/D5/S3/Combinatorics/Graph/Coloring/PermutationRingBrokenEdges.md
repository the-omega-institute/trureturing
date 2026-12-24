# Labellings of a ring with a map on each edge

## Abstract

The number of labellings of a closed ring with a prescribed set of broken edges, for any map on each edge, and the same count with the label at one node prescribed, for a permutation on each edge.

**Theorem 1.1 (Counting labellings by their broken edges).**

$$\forall F \in \operatorname{FiniteType},\; \forall n \in \mathbb{N}, (1 \le n) \Rightarrow (\forall \sigma : \operatorname{Fin}\left(n\right) \to (F \to F), \forall B \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(\{ f : \operatorname{Fin}\left(n\right) \to F \mid \forall i \in \operatorname{Fin}\left(n\right),\; (f\left(i+1\right) \ne \left(\sigma_{i}\right)\left(f\left(i\right)\right)) \Leftrightarrow (i \in B) \}\right) = (\operatorname{card}\left(F\right)-1)^{\operatorname{card}\left(B\right)}+(-1)^{\operatorname{card}\left(B\right)} (\operatorname{card}\left(\{ x : F \mid (\sigma_{n-1} \circ ... \circ \sigma_{0})\left(x\right) = x \}\right)-1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges.card_labellings_broken_exactly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ziqing Li, Yan Yang (2024). *Bounds for DP Color Function and Canonical Labelings*. DOI: [10.1007/s00373-024-02794-5](https://doi.org/10.1007/s00373-024-02794-5). URL: <https://arxiv.org/abs/2210.06000v4>.

*Acknowledgement.* Hemanshu Kaul, Jeffrey A. Mudrock (2021). *On the chromatic polynomial and counting DP-colorings of graphs*. DOI: [10.1016/j.aam.2020.102131](https://doi.org/10.1016/j.aam.2020.102131). URL: <https://arxiv.org/abs/1904.07697>.

*Commentary.*

The nodes of the ring are 0, ..., n-1, and i + 1 is taken modulo n. The edge from i to i + 1 carries a map σ(i) from the finite set F to itself. A labelling f breaks this edge when f(i + 1) differs from σ(i)(f(i)). For n = 1 the single edge is a loop. The composite goes once around the ring in the direction of the edges. It applies σ(0) first and σ(n - 1) last. In Lean it is written as a left fold over the edges. The maps need not be bijective, B is any set of edges, and F may be empty, in which case both sides are 0. The identity is an equality of integers.

Write q for the size of F, k for the size of B and m for the number of fixed points of the composite. Follow an open chain and sum over its last label with a weight that depends on the first and the last label. An unbroken edge moves the weight along σ(i). A broken edge replaces it by its total over the last label minus the moved weight. If no composite of the maps on the edges changes the total weight, then by induction on the length the sum over all labellings of the chain is a combination of two quantities, the weight summed along the composite map and the total weight. Their coefficients are s and (t - s)/q, where every broken edge contributes a factor -1 to s and q - 1 to t. The Lean identity is multiplied by q, so no division occurs. The last edge of the ring closes the chain and is taken as the weight. Its sum over the first label is q - 1 if the edge is broken and 1 if it is unbroken, whatever the last label is. So no map changes the total weight, and the formula follows.

The hypothesis that n is at least 1 provides the node 0 and the successor i + 1. With no node there is one empty labelling, while the formula would give q.

Two special cases follow by substitution. They are not separate Lean declarations. For k = 0 the count is m, so the labellings without a broken edge are as many as the fixed points of the composite. If every map is the identity or one involution without fixed points, the composite is the identity when the number of edges with the involution is even, and then m = q. When that number is odd the composite is the involution, and m = 0.

When all edges are broken and every map is a permutation, the labellings are the colorings of a full cover of the cycle in the sense of correspondence coloring. For cycles of length at least 3, Li and Yang give this count for every full cover, in the proof of their Theorem 3.9. Kaul and Mudrock determine the least number of colorings over all covers. For q at least 2 this is the value at m = 0 for an even cycle and at m = q for an odd cycle. With identity maps the formula gives the chromatic polynomial of the cycle.

**Theorem 1.2 (The count with a prescribed first label).**

$$\forall F \in \operatorname{FiniteType},\; \forall n \in \mathbb{N}, (1 \le n) \Rightarrow (\forall \sigma : \operatorname{Fin}\left(n\right) \to \operatorname{Perm}\left(F\right), \forall B \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \forall a \in F,\; \operatorname{card}\left(F\right) \cdot \operatorname{card}\left(\{ f : \operatorname{Fin}\left(n\right) \to F \mid (f\left(0\right) = a) \land (\forall i \in \operatorname{Fin}\left(n\right),\; (f\left(i+1\right) \ne \left(\sigma_{i}\right)\left(f\left(i\right)\right)) \Leftrightarrow (i \in B)) \}\right) = (\operatorname{card}\left(F\right)-1)^{\operatorname{card}\left(B\right)}+(-1)^{\operatorname{card}\left(B\right)} \left\{\begin{aligned}\operatorname{card}\left(F\right)-1 & (\sigma_{n-1} \circ ... \circ \sigma_{0})\left(a\right) = a\\-1 & (\sigma_{n-1} \circ ... \circ \sigma_{0})\left(a\right) \ne a\end{aligned}\right.)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges.card_labellings_broken_exactly_of_initial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ziqing Li, Yan Yang (2024). *Bounds for DP Color Function and Canonical Labelings*. DOI: [10.1007/s00373-024-02794-5](https://doi.org/10.1007/s00373-024-02794-5). URL: <https://arxiv.org/abs/2210.06000v4>.

*Acknowledgement.* Hemanshu Kaul, Jeffrey A. Mudrock (2021). *On the chromatic polynomial and counting DP-colorings of graphs*. DOI: [10.1016/j.aam.2020.102131](https://doi.org/10.1016/j.aam.2020.102131). URL: <https://arxiv.org/abs/1904.07697>.

*Commentary.*

Here every edge carries a permutation. The other conventions are those of the previous theorem. The last factor is card(F) - 1 if the composite fixes a, and -1 otherwise.

The chain identity is applied with a weight that is zero unless the first label is a. A permutation of the last label does not change the total of this weight. Exactly q - 1 labels at the last node break the last edge, and exactly one does not, because that edge carries a permutation.

Within permutations this is finer than the total count. It gives the number of labellings from each label a, which depends on whether the composite fixes a, and the total retains only the number of fixed labels. It does not contain the previous theorem, which allows arbitrary maps.

The permutation hypothesis cannot be dropped. Take F = {0, 1}, n = 2, σ(0) the identity, σ(1) the constant map 0, B = {0} and a = 0. The first edge is broken only by the label 1 at node 1, and the second edge is then unbroken, so there is exactly one such labelling and the left side is 2. The composite fixes 0, so the right side is 1 - 1 = 0. This example is checked by hand and is not a Lean declaration.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges.card_labellings_broken_exactly`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges.card_labellings_broken_exactly_of_initial`
