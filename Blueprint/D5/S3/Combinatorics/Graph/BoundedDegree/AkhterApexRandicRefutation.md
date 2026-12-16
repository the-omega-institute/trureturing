# A counterexample family for the Randić bound on k-apex trees

## Abstract

Connected k-apex trees of order 4k − 1 violate the conjectured Randić upper bound for every k ≥ 2.

**Definition 1.1 (Conjecture 1).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{SimpleGraph.Adj}\left(G\right)\right)] \forall k \in \mathbb{N},\; (2 \le k \land 4 \cdot k - 1 \le \operatorname{Fintype.card}\left(V\right)) \Rightarrow \left((\operatorname{SimpleGraph.Connected}\left(G\right) \land \operatorname{IsKApexTree}\left(G, k\right)) \Rightarrow (\operatorname{randic}\left(G\right) \le \frac{(\operatorname{Fintype.card}\left(V\right): \mathbb{R})}{2} - \frac{5 - 2 \sqrt{6}}{6} \land (\operatorname{randic}\left(G\right) = \frac{(\operatorname{Fintype.card}\left(V\right): \mathbb{R})}{2} - \frac{5 - 2 \sqrt{6}}{6} \Leftrightarrow \operatorname{HasEqualityProfile}\left(G\right)))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.claim` (`✓ std3`).

*Citation.* Naveed Akhter, Muhammad Kamran Jamil, Ioan Tomescu (2015). *Extremal k-apex Trees for Randic Index*. DOI: [10.48550/arXiv.1512.02127](https://doi.org/10.48550/arXiv.1512.02127). URL: <https://arxiv.org/abs/1512.02127v1>.

*Commentary.*

For every integer k ≥ 2, every finite connected simple graph G of order n ≥ 4k − 1 whose minimum number of vertex deletions leaving an induced tree is k is claimed to satisfy R(G) ≤ n/2 − (5 − 2√6)/6. Equality is claimed to hold exactly when all degrees are two or three and exactly two edges have unequal endpoint degrees. The index sums one reciprocal square root of the endpoint degree product per unordered edge, using the degrees in G.

**Theorem 1.2 (A path with independent apex vertices violates the upper bound).**

$$\neg (\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{SimpleGraph.Adj}\left(G\right)\right)] \forall k \in \mathbb{N},\; (2 \le k \land 4 \cdot k - 1 \le \operatorname{Fintype.card}\left(V\right)) \Rightarrow \left((\operatorname{SimpleGraph.Connected}\left(G\right) \land \operatorname{IsKApexTree}\left(G, k\right)) \Rightarrow (\operatorname{randic}\left(G\right) \le \frac{(\operatorname{Fintype.card}\left(V\right): \mathbb{R})}{2} - \frac{5 - 2 \sqrt{6}}{6} \land (\operatorname{randic}\left(G\right) = \frac{(\operatorname{Fintype.card}\left(V\right): \mathbb{R})}{2} - \frac{5 - 2 \sqrt{6}}{6} \Leftrightarrow \operatorname{HasEqualityProfile}\left(G\right)))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/akhter-jamil-tomescu-2015-k-apex-randic` (refuted) by `D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"akhter-jamil-tomescu-2015-k-apex-randic","declaration_gid":"D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Naveed Akhter, Muhammad Kamran Jamil, Ioan Tomescu (2015). *Extremal k-apex Trees for Randic Index*. DOI: [10.48550/arXiv.1512.02127](https://doi.org/10.48550/arXiv.1512.02127). URL: <https://arxiv.org/abs/1512.02127v1>.

*Commentary.*

Add k independent vertices to a path on 3k − 1 vertices. Join each endpoint to each of the first two apex vertices, and join consecutive blocks of interior vertices to their respective apex vertices in sizes 2, 1 and then 3 for each remaining apex. The graph is connected and simple. Its first apex has degree four, all other vertices have degree three, and the graph has 4k − 1 vertices and 6k − 1 edges.

Deleting the apex set leaves the path. For any deletion set S of size s, subtract the sum of its degrees and add back the edges internal to S once. The surviving edge count minus the surviving order equals 2k − 2s − δ + e(S), where δ indicates that the first apex is deleted and e(S) counts the internal edges. If s < k, this difference is at least one, whereas a tree has one fewer edge than vertices.

The four edges at the first apex contribute 1/√12 each and the remaining 6k − 5 edges contribute 1/3 each. At order 4k − 1 the excess over the proposed bound is (2√3 − 1 − √6)/3. Since 2√6 < 5, squaring gives (1 + √6)² < 12, so the excess is positive. The theorem specializes the family at k = 2 to contradict the universal inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.result`
