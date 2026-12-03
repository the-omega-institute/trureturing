# The 27-vertex path refutes Mella and Pasotti's Conjecture 6.2

## Abstract

Every extended irregular dominating labelling of the 27-vertex path uses at least 16 labels.

**Definition 1.1 (Extended irregular dominating labelling).**

$$\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \operatorname{HasLabeling}\left(n, k\right) \Leftrightarrow \left(\exists c \in \operatorname{Embedding}\left(\operatorname{Fin}\left(k\right), \operatorname{Fin}\left(n\right)\right),\; \exists l \in \operatorname{Embedding}\left(\operatorname{Fin}\left(k\right), \mathbb{N}\right),\; \left(\exists i \in \operatorname{Fin}\left(k\right),\; \operatorname{l}\left(i\right) = 0\right) \land \left(\forall v \in \operatorname{Fin}\left(n\right),\; \exists i \in \operatorname{Fin}\left(k\right),\; \operatorname{dist}\left(\operatorname{pathGraph}\left(n\right), \operatorname{c}\left(i\right), v\right) = \operatorname{l}\left(i\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.HasLabeling` (`✓ std3`).

*Citation.* Lorenzo Mella and Anita Pasotti (2024). *The extended irregular domination problem*. DOI: [10.48550/arXiv.2410.04782](https://doi.org/10.48550/arXiv.2410.04782). URL: <https://arxiv.org/abs/2410.04782v1>.

*Commentary.*

Definition 1.1 and the convention immediately after it apply to the path on n vertices. The embeddings c and l enumerate k distinct labelled vertices and assign distinct natural-number labels. The existence of a zero label and injectivity of l give exactly one zero label. Each vertex v is covered when its graph distance from at least one labelled vertex equals that vertex's label.

**Definition 1.2 (Conjecture 6.2 at n = 27).**

$$claim \Leftrightarrow \operatorname{IsLeast}\left(\{k: \mathbb{N} \mid \operatorname{HasLabeling}\left(27, k\right)\}, 15\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.claim` (`✓ std3`).

*Citation.* Lorenzo Mella and Anita Pasotti (2024). *The extended irregular domination problem*. DOI: [10.48550/arXiv.2410.04782](https://doi.org/10.48550/arXiv.2410.04782). URL: <https://arxiv.org/abs/2410.04782v1>.

*Commentary.*

At n = 27 the ordinary branch of Conjecture 6.2 gives the ceiling of (27 + 3)/2, which is 15. IsLeast asserts that 15 is an attained size and is at most every attained size.

**Theorem 1.3 (The proposed minimum of 15 is impossible).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Mella and Anita Pasotti (2024). *The extended irregular domination problem*. DOI: [10.48550/arXiv.2410.04782](https://doi.org/10.48550/arXiv.2410.04782). URL: <https://arxiv.org/abs/2410.04782v1>.

*Commentary.*

Assign each vertex to one labelled centre that covers it. A centre with positive label g can own at most the two endpoints at offsets minus g and plus g. The capacity bound forces 15 active centres, with labels 1 through 11 all owning two endpoints and exactly one of labels 12 and 13 owning two. Up to reflection, the remaining matching problem has four initial states. If only label 13 is two-sided among the top labels, its endpoints are 0 and 26. If only label 12 is two-sided among them, its endpoints are 0 and 24 or endpoints 1 and 25, up to reflection. When both top labels are two-sided on the path, their overlapping endpoints reserve 0, 24 and 26 and use centres 12 and 13, up to reflection. In each state the search exhausts placements of labels 11 through 1 with disjoint endpoints and distinct centres. The resulting obstruction excludes all labellings with at most 15 labels.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.HasLabeling`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.result`
