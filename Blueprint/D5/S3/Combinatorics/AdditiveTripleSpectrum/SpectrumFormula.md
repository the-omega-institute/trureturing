# An exact finite criterion for the additive triple spectrum

## Abstract

The arbitrary-component additive triple spectrum is given by feasible template partitions and bounded weighted sums.

Johnson and Ravi’s Problem 7.6 asks which ordered triple counts occur in V = (ZMod 3)ⁿ for sets A and B of sizes s and t, when B is the union of at most k pairwise disjoint affine flats of possibly different dimensions. The finite criterion uses the dimension list, the equalities among images of template differences, and a bounded sum of shift weights.

**Definition 1.1 (Finite set of template points).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.flatTemplateFinset`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.flatTemplateFinset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The point finset T consists of the elements of the fixed coordinate template union for the chosen dimension list.

**Definition 1.2 (Type of template differences).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.TemplateDifference`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.TemplateDifference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The elements are vectors in the finite support of differences y − x for x and y in T. An element represents one difference vector, and its multiplicity is recorded separately in the weight of T.

**Definition 1.3 (Singleton zero block).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.HasSingletonZero`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.HasSingletonZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The support must contain zero and the block containing it must consist only of zero. When T is nonempty and the partition is realized by a linear map, this is equivalent to injectivity of the map on T.

**Definition 1.4 (Weight of one partition block).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.blockWeight`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.blockWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each block C of the setoid on the difference support, sum the ordered-pair weights in T of all differences belonging to C. When a linear map realizes the partition and is injective on T, this is the weight of the single image shift indexed by C.

**Definition 1.5 (Finite test for a fixed partition).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.PartitionRealizes`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.PartitionRealizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero block must be a singleton, and the integer rank count of maps realizing the exact equality pattern must be positive. Put m equal to the number of blocks. There must be a subset J of distinct blocks and a natural number q at most 3^n − m with |J| + q = s and the sum of the weights of J equal to z. Each chosen block supplies one shift. The other q shifts come from outside the image support and have weight zero.

**Theorem 1.6 (Attainable counts for at most k disjoint affine flats).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.exists_tripleCount_iff_partitionRealizes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.exists_tripleCount_iff_partitionRealizes` (`✓ std3`). ∎

*Resolves.* `Problems/johnson-ravi-2026-additive-triple-spectrum` (proved) by `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.exists_tripleCount_iff_partitionRealizes`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-2026-additive-triple-spectrum","declaration_gid":"D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.exists_tripleCount_iff_partitionRealizes","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For natural n, s, t, k and z with t > 0, there exist finite sets A and B in V with |A| = s, |B| = t, a disjoint affine-flat decomposition of B with at most k components, and exactly z ordered triples (a, b, b′) satisfying a + b = b′ if and only if some dimension list of length 1 ≤ ℓ ≤ k has d(i) ≤ n for every i and sum of 3^d(i) equal to t, and some partition of its template difference support passes the finite test above.

In the forward direction the affine-flat decomposition gives a translated linear template image. Translation preserves each shift weight, and the linear map induces the required partition. In the reverse direction positivity supplies a single realizing map, the singleton zero block gives injectivity on T, and the bounded selection yields a shift set A of the correct size together with the image union B.

Problem 7.6 assumes n ≥ 1, 1 ≤ s, t ≤ 3^n and k ≥ 1. The Lean equivalence also covers n = 0. In that dimension the same size bounds force s = t = 1, and for k ≥ 1 the unique choice A = B = {0} gives the sole count 1. The rank and bounded-sum criterion determines the value set by finite enumeration of dimension lists, partitions and selections.

For the selection step, take the product with one factor (1 + XY^W) per block of weight W and 3^n − m factors (1 + X). Positivity of the coefficient at (s, z) expresses the same selection condition by `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts`.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.HasSingletonZero`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.PartitionRealizes`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.TemplateDifference`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.blockWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.exists_tripleCount_iff_partitionRealizes`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.flatTemplateFinset`
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount](CollisionCount.md)
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate](FlatTemplate.md)
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward](WeightPushforward.md)
