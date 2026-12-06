# The maximum span at order fifteen

## Abstract

The attainable spans of interval edge colorings on 15 vertices have greatest element 23.

**Definition 1.1 (An attaining coloring).**

$$\mathrm{Coloring}\left(23\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.witness23` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The checker’s endpoint bounds identify every original endpoint with its representative in Fin 15. The pair map preserves all edges and colors, and transports the proven interval spectra to Coloring 23.

**Theorem 1.2 (The attaining graph has 92 edges).**

$$\mathrm{card}\left(\mathrm{edges}\left(witness23\right)\right) = 92$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.witness23_edge_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Distinct endpoint pairs map injectively to the finite typed edge set. Taking the finite set of the mapped list therefore preserves the count of 92.

**Theorem 1.3 (The exact order-15 optimum).**

$$\mathrm{IsGreatest}\left(\{s : \mathrm{Nat} \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(s\right)\right)\}, 23\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Lin’s §11, printed page 31, states: “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” The result settles the indicated case n = 15. Every finite simple graph of order 15 can be labeled by Fin 15; sorting each edge’s endpoints gives the formal representation and preserves its color. The witness attains 23 and the checked upper bound applies to every natural span. The classification over odd orders remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.witness23`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.witness23_edge_count`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15](Events15.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15](Witness15.md)
