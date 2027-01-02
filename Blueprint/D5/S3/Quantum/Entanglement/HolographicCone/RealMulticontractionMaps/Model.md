# Model

## Abstract

Distributional certificates imply finite mixed-arity cut inequalities.

**Theorem 1.1 (delta_nonneg).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.delta_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.delta_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The discrete separation of any two colors is nonnegative in every linearly ordered field.

**Theorem 1.2 (dist_nonneg).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Every input-word distance is nonnegative when the input coefficients are nonnegative.

**Theorem 1.3 (atom_nonneg).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Every coordinate of a point mass is nonnegative.

**Theorem 1.4 (atom_average).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_average`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The expectation of a function under the average of two point masses is the arithmetic mean of its values at the two support points. The support points may coincide.

Finite graphs have nonnegative capacities and injectively placed boundary parties. An input or output color set may be any finite nonempty type, with independently varying arity for each term. Each output law is a probability distribution on whole boundary-preserving colorings of the input product. Average separation controls every pair of input words. Pulling these colorings through minimizing input cuts bounds the output multiway-cut costs.

**Definition 1.5 (Graph).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Graph`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A capacitated graph has a boundary map b from parties A to vertices V, two endpoint maps l and r from edges E to V, and a nonnegative capacity w on every edge. Finiteness and injectivity are assumptions of the results that use them, rather than fields of this structure.

**Definition 1.6 (δ).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.δ`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.δ` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any color type C, the discrete separation of x and y is zero when x equals y and one otherwise, with values in the coefficient field K.

**Definition 1.7 (cut).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.cut`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.cut` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For a coloring c of the vertices, cut is the sum over all edges of the capacity times the discrete separation of the endpoint colors. Parallel edges and loops are permitted.

**Definition 1.8 (opt).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.opt`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.opt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For prescribed boundary colors B, opt selects a coloring of minimum cut cost among all colorings extending B whenever such a coloring exists. If no extension exists, it selects an arbitrary coloring. An injective boundary map guarantees an extension.

**Definition 1.9 (S).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.S`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.S` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The entropy S of boundary colors B is the cut cost of opt g B. Under an injective boundary map it is exactly the minimum cost among all extensions of B.

**Theorem 1.10 (minimum).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For every finite graph g with injective boundary map and every coloring B into a finite nonempty color type, opt g B agrees with B at every boundary vertex. Its cut cost is at most that of every other boundary-compatible coloring.

**Definition 1.11 (Spec).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Spec`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Spec` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A mixed-arity inequality specification consists of the boundary input and output words x and y, nonnegative input coefficients alpha and nonnegative output coefficients beta. Every input coordinate and output coordinate has its own color type.

**Definition 1.12 (Cube).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Cube`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Cube` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The input-word type Cube X is the dependent product of the color types X i over the input indices i.

**Definition 1.13 (dist).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The input distance between words u and v is the sum over input indices i of alpha i times the discrete separation of their i-th colors.

**Definition 1.14 (Holds).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Holds`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Holds` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The inequality holds on g when the beta-weighted sum of output boundary multiway-cut minima is at most the alpha-weighted sum of input boundary multiway-cut minima.

**Definition 1.15 (Valid).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Valid`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Valid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A specification is valid when its inequality holds on every finite capacitated graph with injectively placed boundary parties.

**Definition 1.16 (Part).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Part`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Part` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For an output index j, Part s j is the type of whole colorings from the input-word product into the j-th output color type that send every prescribed boundary input word to its prescribed output color.

**Definition 1.17 (Finite enumeration of boundary-preserving whole colorings).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.partFintype`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.partFintype` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For each output index j, the finite input-word product and finite output color type make Part s j finite. The instance partFintype chooses a finite enumeration of this type, including the empty type when the boundary constraints are incompatible. Every law normalization and expected-separation sum uses this same enumeration.

**Definition 1.18 (Law).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Law`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Law` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A law is a family indexed by outputs j, assigning one coefficient in K to each boundary-preserving whole coloring in Part s j. Nonnegativity and normalization are separate certificate conditions.

**Definition 1.19 (sep).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.sep`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.sep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Given a law m and input words u and v, sep s m j u v is the sum of m j p times the discrete separation of p u and p v over all boundary-preserving output colorings p.

**Definition 1.20 (IsDistributionalMulticontractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.IsDistributionalMulticontractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.IsDistributionalMulticontractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A distributional multicontraction certificate has nonnegative law coefficients, total mass one at each output, and beta-weighted expected output separation at most the alpha-weighted input distance for every pair of input words.

**Definition 1.21 (atom).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The point mass atom x takes value one at x and zero elsewhere, with coefficients in K.

**Theorem 1.22 (atom_sum).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

On any finite type, the sum of atom x y times f y over all y equals f x. The identity needs only the field operations and does not require an order.

**Theorem 1.23 (exchange).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any assignment f of an input word to each vertex, the alpha-weighted sum of coordinate cut costs equals the sum over edges of their capacities times the input distance between the two endpoint words.

**Theorem 1.24 (distributional_mcm_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.distributional_mcm_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.distributional_mcm_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Every distributional multicontraction certificate proves validity on all finite graphs with injective boundary maps. The coefficients are nonnegative and every input and output color type is finite and nonempty; their arities may vary independently.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Cube`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Graph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Holds`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.IsDistributionalMulticontractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Law`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Part`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.S`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Spec`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.Valid`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_average`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_nonneg`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.atom_sum`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.cut`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.delta_nonneg`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.dist_nonneg`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.distributional_mcm_sound`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.exchange`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.minimum`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.opt`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.partFintype`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.sep`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model.δ`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas](../RealContractionMaps/Farkas.md)
