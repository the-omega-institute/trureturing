# Gap

## Abstract

Ternary midpoint distributions and the wheel cut minimum.

Six prescribed attachments connect to three interior vertices in a triangle. Attachment edges have capacity two and interior edges have capacity one. Every boundary coloring with the prescribed attachment colors has minimum cut cost eight. Midpoints of ternary point masses provide the probability vectors for the simplex obstruction.

**Definition 1.1 (T).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.T`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.T` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The ternary color type T is Fin 3.

**Definition 1.2 (Six).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Six`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Six` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The type Six is Fin 6, indexing six terminal attachments or six simplex points.

**Definition 1.3 (tv).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.tv`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.tv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The total-variation distance between two functions on a finite color type is half the sum of the absolute differences of their coordinates.

**Definition 1.4 (Simplex).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Simplex`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Simplex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A function on a finite color type lies in the probability simplex when each coordinate is nonnegative and the sum of all coordinates equals one.

**Definition 1.5 (IsSimplexMulticontractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.IsSimplexMulticontractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.IsSimplexMulticontractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A simplex multicontraction map assigns a simplex probability vector to every input word and output index, takes the prescribed point mass at each boundary input word, and has beta-weighted total-variation distance bounded by the alpha-weighted input distance at every input pair.

**Definition 1.6 (lab).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.lab`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.lab` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The six attachment colors are zero, one, one, two, two, zero in that order.

**Definition 1.7 (wheel).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any attachment map b from Six to the party type A, wheel has vertex type A plus T and nine edges. Six edges of capacity two join the prescribed party vertices to three interior vertices, and three edges of capacity one form the interior triangle. Boundary vertices are the A summand.

**Theorem 1.8 (wheel_exact).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

If the boundary coloring B gives the six attachments their prescribed lab colors, the minimum ternary multiway-cut cost of wheel b is exactly eight. The attachment map may identify attachments when these color constraints remain consistent.

**Definition 1.9 (mid).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The midpoint distribution mid x y is half the sum of the point masses at ternary colors x and y, including the degenerate case x equals y.

**Theorem 1.10 (mid_simplex).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid_simplex`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid_simplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Every midpoint of two ternary point masses has nonnegative coordinates summing to one.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.IsSimplexMulticontractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Simplex`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Six`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.T`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.lab`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid_simplex`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.tv`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel_exact`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model](Model.md)
