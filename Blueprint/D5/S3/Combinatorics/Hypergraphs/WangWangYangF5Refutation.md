# The fixed-support maximum for two F5-free color layers

## Abstract

The two-color maximum at fixed support gives a five-vertex counterexample to Wang, Wang, and Yang's bound.

**Definition 1.1 (Copies of F5 in exactly two colors).**

$$\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; \operatorname{HasTwoColoredF5}\left(H\right) \Leftrightarrow (\exists f \in \operatorname{Embedding}\left(\operatorname{Fin}\left(5\right), \operatorname{Fin}\left(n\right)\right),\; \exists i \in \operatorname{Fin}\left(p\right),\; \exists j \in \operatorname{Fin}\left(p\right),\; \exists k \in \operatorname{Fin}\left(p\right),\; \operatorname{DistinctCount}\left(i, j, k\right) = 2 \land \left(\operatorname{map}\left(f, \operatorname{edge}\left(0, 1, 2\right)\right) \in \operatorname{edges}\left(H_{i}\right) \land \left(\operatorname{map}\left(f, \operatorname{edge}\left(0, 1, 3\right)\right) \in \operatorname{edges}\left(H_{j}\right) \land \operatorname{map}\left(f, \operatorname{edge}\left(2, 3, 4\right)\right) \in \operatorname{edges}\left(H_{k}\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.HasTwoColoredF5` (`✓ std3`).

*Citation.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

The finite types Fin n and Fin p index vertices and colors. Each layer is a KHypergraph with a finite set of three-element edges. Embedding denotes an injective vertex map. The notation edge(a, b, c) denotes the finite set of the three listed vertices, and map applies the embedding to that set. The three pattern edges correspond to abc, abd, cde. DistinctCount(i, j, k) is the cardinality of the set of selected colors. The same triple can occur in different layers.

**Definition 1.2 (Edges unused by support copies).**

$$\forall n \in \mathbb{N},\; \forall U \in \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; \forall e \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; e \in \operatorname{unusedEdges}\left(U\right) \Leftrightarrow (e \in \operatorname{edges}\left(U\right) \land \left(\neg \operatorname{OccursInF5}\left(e, U\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.unusedEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

OccursInF5(e, U) holds when an embedding of the five pattern vertices maps all three pattern edges into the edge set of U and e equals one of those three image edges. The filter keeps precisely the edges of U for which this fails.

**Theorem 1.3 (Exact maximum for a fixed support).**

$$\forall n \in \mathbb{N},\; \forall U \in \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; \operatorname{IsGreatest}\left(\operatorname{FeasibleTotals}\left(U\right), \left|\operatorname{edges}\left(U\right)\right| + \left|\operatorname{unusedEdges}\left(U\right)\right|\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.fixedSupportMaximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

FeasibleTotals(U) is the set of natural numbers m for which there exist two layers on the same vertices whose edge sets have union equal to edges(U), which have no exactly-two-color F5, and whose edge counts sum to m. IsGreatest asserts both membership in that set and an upper bound on every element. This holds for every support U, including the empty support. If a support copy has a doubled edge, choose available colors on its other two edges. If those colors agree, choose the opposite color on the doubled edge. Otherwise choose either color there. The resulting exactly-two-color copy forces the overlap to lie among the unused edges. The total is the cardinality of the union plus that of the overlap. The pair with all of U in layer 0 and just the unused edges in layer 1 attains the bound. Every exactly-two-color copy would have to use a layer 1 edge in a support copy, contradicting its unusedness.

**Definition 1.4 (The published conjecture).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; (0 < n) \Rightarrow \left((2 \le p) \Rightarrow \left((\neg \operatorname{HasTwoColoredF5}\left(H\right)) \Rightarrow \sum_{i \in \operatorname{Fin}\left(p\right)} \left|\operatorname{edges}\left(H_{i}\right)\right| \le \operatorname{max}\left(\operatorname{choose}\left(n, 3\right), p \times \left\lfloor\frac{n}{3}\right\rfloor \times \left\lfloor\frac{n + 1}{3}\right\rfloor \times \left\lfloor\frac{n + 2}{3}\right\rfloor\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim` (`✓ std3`).

*Citation.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

The Electronic Journal of Combinatorics, Section 5, page 22, Conjecture 23, is Conjecture 5.2 in arXiv v2. The vertex count n is positive and the layer count p is at least two. The sum counts each selected triple once per layer containing it. The two terms are the binomial coefficient and p times the product of the three displayed floors. Natural-number division by three implements those floors.

**Theorem 1.5 (The repeated star refutes the conjecture).**

$$\neg (\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; (0 < n) \Rightarrow \left((2 \le p) \Rightarrow \left((\neg \operatorname{HasTwoColoredF5}\left(H\right)) \Rightarrow \sum_{i \in \operatorname{Fin}\left(p\right)} \left|\operatorname{edges}\left(H_{i}\right)\right| \le \operatorname{max}\left(\operatorname{choose}\left(n, 3\right), p \times \left\lfloor\frac{n}{3}\right\rfloor \times \left\lfloor\frac{n + 1}{3}\right\rfloor \times \left\lfloor\frac{n + 2}{3}\right\rfloor\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/wang-wang-yang-2026-two-colored-f5` (refuted) by `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wang-wang-yang-2026-two-colored-f5","declaration_gid":"D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

Take U to be the six triples containing 0 on Fin 5. Every vertex occurs. An embedded F5 would have three edges containing 0. Injectivity would give 0 a single preimage in all three pattern edges, whose intersection is empty. Thus every edge of the star is unused. The attaining pair repeats the star and contributes twelve edge copies, exceeding both the binomial bound of ten and the floor-product bound of eight. The version restricted to sufficiently large n remains unresolved in the sources inspected.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.HasTwoColoredF5`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.fixedSupportMaximum`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.unusedEdges`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/ZhangThresholdIndependenceRefutation](ZhangThresholdIndependenceRefutation.md)
