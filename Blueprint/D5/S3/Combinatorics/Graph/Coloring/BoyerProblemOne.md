# Boyer et al. Problem 1

## Abstract

A triangle-free Hall partition characterizes the prescribed well-hued sequence.

**Definition 1.1 (The finite well-hued sequence).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; (\operatorname{PaperSequence}\left(G, k\right)) \Leftrightarrow ((\operatorname{chromaticNumber}\left(G\right) = \operatorname{toENat}\left(\operatorname{card}\left(V\right) - k\right)) \land (\forall j \in Nat,\; (1 \le j) \Rightarrow ((j \le \operatorname{card}\left(V\right) - k) \Rightarrow (\forall S \in \operatorname{Set}\left(V\right),\; (\operatorname{Maximal}\left((\lambda T: \operatorname{Set}\left(V\right) \mapsto \operatorname{Colorable}\left(\operatorname{induce}\left(G, T\right), j\right)), S\right)) \Rightarrow (((j \le k) \Rightarrow (\operatorname{ncard}\left(S\right) = 2 \cdot j)) \land ((k < j) \Rightarrow (\operatorname{ncard}\left(S\right) = j + k)))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.PaperSequence` (`✓ std3`).

*Citation.* Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico (2025). *Well-hued graphs with first difference two*. DOI: [10.48550/arXiv.2506.04993](https://doi.org/10.48550/arXiv.2506.04993). URL: <https://arxiv.org/abs/2506.04993v1>.

*Commentary.*

For each positive j through the chromatic number, Maximal uses inclusion on vertex sets whose induced graph admits a j-coloring. Each set may use its own coloring. The chromatic number is the natural number card(V) minus k, coerced to the extended naturals.

**Definition 1.2 (The Hall partition of the complement).**

$$\forall V \in Type,\; \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; (\operatorname{HallPartition}\left(H, k\right)) \Leftrightarrow (\exists A \in \operatorname{Set}\left(V\right),\; (\operatorname{ncard}\left(A\right) = k) \land ((\operatorname{IsIndepSet}\left(H, \operatorname{compl}\left(A\right)\right)) \land (\forall Y \in \operatorname{Set}\left(V\right),\; (\operatorname{subset}\left(Y, \operatorname{compl}\left(A\right)\right)) \Rightarrow ((\operatorname{ncard}\left(Y\right) = k) \Rightarrow (\exists M \in \operatorname{Subgraph}\left(H\right),\; (\operatorname{IsMatching}\left(M\right)) \land ((\operatorname{verts}\left(M\right) = \operatorname{union}\left(A, Y\right)) \land (\forall x \in V,\; \forall z \in V,\; (\operatorname{Adj}\left(M, x, z\right)) \Rightarrow ((\operatorname{mem}\left(x, A\right)) \Leftrightarrow (\operatorname{mem}\left(z, Y\right))))))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.HallPartition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico (2025). *Well-hued graphs with first difference two*. DOI: [10.48550/arXiv.2506.04993](https://doi.org/10.48550/arXiv.2506.04993). URL: <https://arxiv.org/abs/2506.04993v1>.

*Commentary.*

The set A and its complement partition the carrier. The complement of A is independent in H. Each k-element subset Y of that side has a matching saturating A and Y, with each edge joining the two sides. The Hall condition is stated as the existence of these matchings.

**Theorem 1.3 (Characterization throughout the range n ≥ 2k + 2).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; (2 \cdot k + 2 \le \operatorname{card}\left(V\right)) \Rightarrow (((\operatorname{chromaticNumber}\left(G\right) = \operatorname{toENat}\left(\operatorname{card}\left(V\right) - k\right)) \land (\forall j \in Nat,\; (1 \le j) \Rightarrow ((j \le \operatorname{card}\left(V\right) - k) \Rightarrow (\forall S \in \operatorname{Set}\left(V\right),\; (\operatorname{Maximal}\left((\lambda T: \operatorname{Set}\left(V\right) \mapsto \operatorname{Colorable}\left(\operatorname{induce}\left(G, T\right), j\right)), S\right)) \Rightarrow (((j \le k) \Rightarrow (\operatorname{ncard}\left(S\right) = 2 \cdot j)) \land ((k < j) \Rightarrow (\operatorname{ncard}\left(S\right) = j + k))))))) \Leftrightarrow ((\operatorname{CliqueFree}\left(\operatorname{compl}\left(G\right), 3\right)) \land (\exists A \in \operatorname{Set}\left(V\right),\; (\operatorname{ncard}\left(A\right) = k) \land ((\operatorname{IsIndepSet}\left(\operatorname{compl}\left(G\right), \operatorname{compl}\left(A\right)\right)) \land (\forall Y \in \operatorname{Set}\left(V\right),\; (\operatorname{subset}\left(Y, \operatorname{compl}\left(A\right)\right)) \Rightarrow ((\operatorname{ncard}\left(Y\right) = k) \Rightarrow (\exists M \in \operatorname{Subgraph}\left(\operatorname{compl}\left(G\right)\right),\; (\operatorname{IsMatching}\left(M\right)) \land ((\operatorname{verts}\left(M\right) = \operatorname{union}\left(A, Y\right)) \land (\forall x \in V,\; \forall z \in V,\; (\operatorname{Adj}\left(M, x, z\right)) \Rightarrow ((\operatorname{mem}\left(x, A\right)) \Leftrightarrow (\operatorname{mem}\left(z, Y\right))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result` (`✓ std3`). ∎

*Resolves.* `Problems/boyer-kuenzel-lyle-pellico-2025-problem-one` (proved) by `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"boyer-kuenzel-lyle-pellico-2025-problem-one","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico (2025). *Well-hued graphs with first difference two*. DOI: [10.48550/arXiv.2506.04993](https://doi.org/10.48550/arXiv.2506.04993). URL: <https://arxiv.org/abs/2506.04993v1>.

*Commentary.*

Problem 1 in Section 3 of arXiv:2506.04993v1 asks for the characterization for connected G with 2k + 1 < n < 3k. In the following specialization, PaperSequence and HallPartition have the expansions above. The strict lower bound gives 2k + 2 ≤ n.

$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in Nat,\; (\operatorname{Connected}\left(G\right)) \Rightarrow ((2 \cdot k + 1 < \operatorname{card}\left(V\right)) \Rightarrow ((\operatorname{card}\left(V\right) < 3 \cdot k) \Rightarrow ((\operatorname{PaperSequence}\left(G, k\right)) \Leftrightarrow ((\operatorname{CliqueFree}\left(\operatorname{compl}\left(G\right), 3\right)) \land (\operatorname{HallPartition}\left(\operatorname{compl}\left(G\right), k\right))))))$

The Lean theorem quantifies over all finite simple graphs with 2k + 2 ≤ n and every natural number k.

In a triangle-free complement each color class of G has at most two vertices. Pairing the two-vertex color classes gives the coloring and matching correspondence on each induced subgraph. The uniform maximal orders force the complement to be triangle-free and its maximum matching size to be k.

The tight Tutte deletion count and triple exposure yield a barrier A of size k with independent complement. The pair exposure used in the barrier argument follows from triple exposure. Applying the k-color extension property to Y supplies a matching saturating A and Y.

In the reverse direction, for j ≤ k every j-colorable set lies inside A together with a k-element subset of the independent side. This union has a perfect matching. Alternating-path augmentation allows one more vertex whenever the current order is below 2j. For j > k, extend the independent-side part to min(j, n − k) vertices and use a matching on a k-element subset. The resulting maximal orders are 2j through level k and j + k through the chromatic number n − k.

At the lower boundary, the connected cycle C₅ has k = 2 and n = 2k + 1. Every maximal independent set has size two because no vertex dominates the cycle and no three vertices are independent. Deleting any vertex gives a bipartite path, and the whole odd cycle requires a third color, which can be used on the deleted vertex. Thus the maximal orders are (2, 4, 5) and the chromatic number is three. The complement is also a five-cycle, whose independence number is two, so it has no independent side of size three as required by the Hall partition.

Boyer, Kuenzel, Lyle and Pellico posed Problem 1 and gave the Hall characterization in Theorem 6 for connected graphs with k ≥ 2 and n ≥ 3k. The formal proof uses Mathlib's Tutte theorem to obtain a tight deletion set. Simultaneous exposure of vertices by maximum matchings forces each remaining component to be a singleton.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.HallPartition`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.PaperSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure](WellHuedTutteExposure.md)
