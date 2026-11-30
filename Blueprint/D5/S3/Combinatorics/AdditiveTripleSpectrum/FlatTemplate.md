# A coordinate template for disjoint affine flats

## Abstract

Fixed coordinate templates classify disjoint unions of affine flats by their injective linear images up to translation.

**Definition 1.1 (Offset coordinate indices).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.TemplateOffsetIndex`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.TemplateOffsetIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For ℓ components, the offset coordinates are indexed by the elements of Fin ℓ with nonzero value.

**Definition 1.2 (Template vector space).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.FlatTemplateSpace`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.FlatTemplateSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a dimension list d indexed by Fin ℓ, the space over ZMod 3 has one direction block of dimension d(i) for each component i and one offset coordinate for each nonzero component index.

**Definition 1.3 (Offset of a component).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateOffset`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The component at index zero uses the zero offset. Every other component uses the unit vector at its own offset coordinate.

**Definition 1.4 (Direction coordinate inclusion).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateDirection`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateDirection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear inclusion places a direction vector in the block for component i, with all other direction and offset coordinates zero.

**Definition 1.5 (Point in a template component).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templatePoint`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templatePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add the offset of component i to the image of a direction vector under its coordinate inclusion.

**Definition 1.6 (Template component).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The i-th template flat is the range of its point map on the direction coordinates.

**Definition 1.7 (Union of template components).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.flatTemplate`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.flatTemplate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the union of the template flats over Fin ℓ. For ℓ equal to zero this union is empty.

**Theorem 1.8 (Pairwise disjoint template flats).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat_pairwiseDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat_pairwiseDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Different component indices have different offsets. Every point in a component has that component’s offset coordinates, so the flats are pairwise disjoint.

**Theorem 1.9 (Dimension of the template space).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.finrank_flatTemplateSpace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.finrank_flatTemplateSpace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dimension is the sum of the d(i) plus ℓ − 1, with natural subtraction at ℓ equal to zero.

**Theorem 1.10 (Cardinality of the template union).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.ncard_flatTemplate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.ncard_flatTemplate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The union has the sum of the 3^d(i) points. Each component has that power of three points because its point map is injective.

**Definition 1.11 (Affine translate of a direction space).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.translatedSubmodule`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.translatedSubmodule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a point a and a submodule U of Fin n → ZMod 3, the translated set consists of a + u for u in U.

**Definition 1.12 (Disjoint decomposition with prescribed dimensions).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.HasFlatDecomposition`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.HasFlatDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set B has this decomposition if there are offsets and direction submodules with the prescribed dimensions d(i), the corresponding translates are pairwise disjoint, and their union equals B.

**Theorem 1.13 (Characterization by translated linear images).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.hasFlatDecomposition_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.hasFlatDecomposition_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A set B has a disjoint flat decomposition of dimensions d exactly when B is a translate of the image of the template under a linear map to Fin n → ZMod 3 that is injective on the template union. For a nonempty component list, send each direction block to the corresponding direction space using a basis, and each offset vector to the offset difference from component zero. Conversely, injectivity on the union preserves the component dimensions and disjointness.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.FlatTemplateSpace`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.HasFlatDecomposition`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.TemplateOffsetIndex`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.finrank_flatTemplateSpace`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.flatTemplate`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.hasFlatDecomposition_iff`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.ncard_flatTemplate`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateDirection`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateFlat_pairwiseDisjoint`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templateOffset`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.templatePoint`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.translatedSubmodule`
