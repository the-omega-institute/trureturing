# Subtree-length laws of weighted stars

## Abstract

On a finite weighted star the subtree-span law and the first-pair and ordered-tail law determine one another.

**Theorem 1.1 (Weighted stars and sorted profiles).**

$$2 \le n \Rightarrow \left(\operatorname{Injective}\left(\mathit{palette}\right) \Rightarrow \left(\operatorname{WeightPreservingStarIsoExists}\left(\mathit{palette}, c, d\right) \Leftrightarrow \operatorname{sortProfile}\left(c\right) = \operatorname{sortProfile}\left(d\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.weightedIso_iff_sortProfile_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

The center has degree at least two and all other vertices have degree one. A weight-preserving graph isomorphism fixes the center and matches leaf lengths. Conversely, a match of the sorted index profiles gives a permutation of the leaves and the corresponding weight-preserving isomorphism.

**Theorem 1.2 (Spokes of the minimal subtree).**

$$2 \le \operatorname{card}\left(S\right) \Rightarrow \operatorname{spanEdges}\left(S\right) = \operatorname{image}\left(\mathit{spoke}, S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanEdges_eq_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

The span is the union of the edges on the unique simple paths between selected leaves. When at least two leaves are selected, every such path uses the spokes of its endpoints, and each selected leaf occurs in one of those pairs.

**Theorem 1.3 (Cumulative subtree lengths).**

$$\operatorname{spanSequence}\left(\mathit{palette}, c, \mathit{sigma}\right) = \operatorname{cumulative}\left(\operatorname{read}\left(\mathit{palette}, c, \mathit{sigma}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

For a palette of size m and n = r + 2 leaves, the first recorded length is the sum of the first two spokes. Each later spanning subtree adds precisely the spoke of the newly selected leaf.

**Theorem 1.4 (Equality of span laws and pair-and-tail laws).**

$$\operatorname{spanLaw}\left(\mathit{palette}, \mathit{mu}\right) = \operatorname{spanLaw}\left(\mathit{palette}, \mathit{nu}\right) \Leftrightarrow \operatorname{law}\left(\mathit{palette}, \mathit{mu}\right) = \operatorname{law}\left(\mathit{palette}, \mathit{nu}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

Cumulative summation maps the initial pair sum and ordered tail to the sequence of subtree lengths. Taking the initial coordinate and consecutive differences inverts this map. The point masses therefore give equivalent tests for equality of the full laws.

**Theorem 1.5 (Identifiability from the whole sequence).**

$$\operatorname{StrictMono}\left(\mathit{palette}\right) \Rightarrow \left(m \le 2 \cdot n - 2 \Rightarrow \operatorname{Injective}\left(\operatorname{spanLaw}\left(\mathit{palette}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

Strictly increasing palettes of at most 2n − 2 lengths give injectivity on signed masses, where n is the number of leaves. Lin's positive-edge model is included. The observation is the joint sequence from W₂ to Wₙ under a uniform ordering of the distinct leaves.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanEdges_eq_image`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.weightedIso_iff_sortProfile_eq`
- Dependency: [D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel](LinWeightedStarKernel.md)
