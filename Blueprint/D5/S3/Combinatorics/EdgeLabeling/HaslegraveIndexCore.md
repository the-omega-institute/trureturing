# Edge-label indices and bounded root walks

## Abstract

Signed root-walk coefficient vectors bound graph order in terms of the difference index.

**Definition 1.1 (Distinct edge sums).**

$$\operatorname{S}(G,f) = \{f(u)+f(v) | uv \in  \operatorname{E}(G)\}$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.edgeSums` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

For a finite simple graph G and an integer labeling f, the two orientations of an edge give the same sum. Haslegrave defines the edge sum in Section 1, printed page 1.

**Definition 1.2 (Distinct absolute differences).**

$$\operatorname{D}(G,f) = \{|f(v)-f(u)| | uv \in  \operatorname{E}(G)\}$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.edgeDiffs` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

Haslegrave defines the absolute difference in Section 1, printed page 1. The Lean set uses natural absolute values, whose casts recover the nonnegative integer values.

**Definition 1.3 (Least number of distinct sums).**

$$\operatorname{sum}(G) = \operatorname{min} \{|\operatorname{S}(G,f)| | f : \operatorname{V}(G) \to  \mathbb{Z}, \operatorname{Injective}(f)\}$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.sumIndex` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

The minimum ranges over all integer injections. It is attained because an integer injection exists on every finite carrier.

**Definition 1.4 (Least number of distinct differences).**

$$\operatorname{dif}(G) = \operatorname{min} \{|\operatorname{D}(G,f)| | f : \operatorname{V}(G) \to  \mathbb{Z}, \operatorname{Injective}(f)\}$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.diffIndex` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

The difference index uses its own minimum over the same collection of injections.

**Theorem 1.5 (Every vertex degree bounds the sum index from below).**

$$\operatorname{deg}(G,v) \leq  \operatorname{sum}(G)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.degree_le_sumIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an injective labeling, each neighbor of v contributes a different edge sum at v.

**Theorem 1.6 (A bound from walks of length at most R).**

$$|\operatorname{V}(G)| \leq  (2\times R+1) ^{\operatorname{dif}(G)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every vertex has a walk from a common root of length at most R. Choose an injection attaining the difference index. A walk gives one signed count for each distinct absolute edge difference. Each count is between minus R and R. The counts recover the endpoint label from the root label, so they distinguish the vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.degree_le_sumIndex`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.diffIndex`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.edgeDiffs`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.edgeSums`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.sumIndex`
