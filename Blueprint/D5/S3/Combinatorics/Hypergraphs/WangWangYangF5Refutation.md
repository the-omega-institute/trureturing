# A five-vertex counterexample to the two-colored F5 bound

## Abstract

A five-vertex star repeated in two color layers refutes Wang, Wang, and Yang's two-colored F5 bound.

**Definition 1.1 (Copies of F5 in exactly two colors).**

$$\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; \operatorname{HasTwoColoredF5}\left(H\right) \Leftrightarrow (\exists f \in \operatorname{Embedding}\left(\operatorname{Fin}\left(5\right), \operatorname{Fin}\left(n\right)\right),\; \exists i \in \operatorname{Fin}\left(p\right),\; \exists j \in \operatorname{Fin}\left(p\right),\; \exists k \in \operatorname{Fin}\left(p\right),\; \left|\left\{i, j, k\right\}\right| = 2 \land \left(\operatorname{map}\left(f, \left\{0, 1, 2\right\}\right) \in \operatorname{edges}\left(H_{i}\right) \land \left(\operatorname{map}\left(f, \left\{0, 1, 3\right\}\right) \in \operatorname{edges}\left(H_{j}\right) \land \operatorname{map}\left(f, \left\{2, 3, 4\right\}\right) \in \operatorname{edges}\left(H_{k}\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.HasTwoColoredF5` (`✓ std3`).

*Citation.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

The finite types Fin n and Fin p index the vertices and colors. Each layer is a KHypergraph with a finite set of three-element edges. Embedding denotes an injective vertex map, and map applies it to a finite edge. The edges on the five labels 0, 1, 2, 3, 4 correspond to abc, abd, cde. The colors i, j, k select those three edge copies, and their set has cardinality exactly two. The same triple can occur in different layers.

**Definition 1.2 (The published conjecture).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; (0 < n) \Rightarrow \left((2 \le p) \Rightarrow \left((\neg \operatorname{HasTwoColoredF5}\left(H\right)) \Rightarrow \sum_{i \in \operatorname{Fin}\left(p\right)} \left|\operatorname{edges}\left(H_{i}\right)\right| \le \operatorname{max}\left(\operatorname{choose}\left(n, 3\right), p \times \left\lfloor\frac{n}{3}\right\rfloor \times \left\lfloor\frac{n + 1}{3}\right\rfloor \times \left\lfloor\frac{n + 2}{3}\right\rfloor\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim` (`✓ std3`).

*Citation.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

The Electronic Journal of Combinatorics, Section 5, page 22, Conjecture 23, is Conjecture 5.2 in arXiv v2. The vertex count n is positive and the layer count p is at least two. The sum counts each selected triple once per layer containing it. The two terms are the binomial coefficient and p times the product of the three displayed floors. Natural-number division by three implements those floors.

**Theorem 1.3 (The repeated star refutes the conjecture).**

$$\neg (\forall n \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall H \in \operatorname{Fin}\left(p\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right),\; (0 < n) \Rightarrow \left((2 \le p) \Rightarrow \left((\neg \operatorname{HasTwoColoredF5}\left(H\right)) \Rightarrow \sum_{i \in \operatorname{Fin}\left(p\right)} \left|\operatorname{edges}\left(H_{i}\right)\right| \le \operatorname{max}\left(\operatorname{choose}\left(n, 3\right), p \times \left\lfloor\frac{n}{3}\right\rfloor \times \left\lfloor\frac{n + 1}{3}\right\rfloor \times \left\lfloor\frac{n + 2}{3}\right\rfloor\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/wang-wang-yang-2026-two-colored-f5` (refuted) by `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wang-wang-yang-2026-two-colored-f5","declaration_gid":"D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

On Fin 5 each of the two layers consists of all triples containing 0. Each of the five vertices occurs, and each layer has six edges. An embedded F5 would have three edges containing 0. By injectivity their common vertex would have a single preimage in all three pattern edges, whose intersection is empty. Thus the repeated star is two-colored F5-free. The two layers contribute twelve edge copies, exceeding both the binomial bound of ten and the floor-product bound of eight. The version restricted to sufficiently large n remains unresolved in the sources inspected.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.HasTwoColoredF5`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/ZhangThresholdIndependenceRefutation](ZhangThresholdIndependenceRefutation.md)
