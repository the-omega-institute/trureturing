# The continued Cauchy compound on the antisymmetric cube

## Abstract

The signed ordered-chamber extension and the Cauchy product kernel.

**Theorem 1.1 (Coordinate permutations preserve the cube measure).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.permute_cubeMeasure`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.permute_cubeMeasure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cube measure is the product of copies of Lebesgue measure restricted to the open interval from zero to m. The permutation action sends a tuple x to the tuple whose i-th coordinate is x at the inverse image of i.

**Theorem 1.2 (The ordered chambers give an exact decomposition of the cube measure).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.cubeMeasure_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.cubeMeasure_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every tuple with distinct coordinates in the cube has a unique sorting permutation. The chambers are pairwise disjoint. A coordinate equality defines a proper linear hyperplane, so the finite union of all such equalities has Lebesgue measure zero. Each contribution to the product measure is the pushforward of the original Lebesgue measure restricted to the ordered chamber.

**Theorem 1.3 (Signed extension on each copy of the ordered chamber).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.signedExtension_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.signedExtension_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the chamber indexed by a permutation, evaluate the input at the inverse-permuted tuple, multiply by the permutation sign, and divide by the square root of k factorial. The squared norms of the unnormalized copies are equal and sum over all k factorial chambers.

**Definition 1.4 (The chamber and antisymmetric cube spaces are unitarily equivalent).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.chamberAntisymmetricEquiv`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.chamberAntisymmetricEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An antisymmetric function transforms almost everywhere by the sign under each coordinate permutation. Restricting it to the ordered chamber and multiplying by the square root of k factorial recovers the input of the signed extension. At degree one there is a single chamber and the normalization is one.

**Theorem 1.5 (The product operator transports to the determinant operator).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.continuedCauchyProductOp_intertwines`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.continuedCauchyProductOp_intertwines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrating over the permuted input chambers gives one signed product per permutation. Reindexing each coordinate product puts that sum in the determinant expansion. Permuting the output tuple permutes the determinant rows and supplies its sign. These two identities give the operator equality after normalized signed extension.

The existing square-integrable scalar majorant controls the product kernel throughout the closed interval from minus N to N. At either endpoint a shift N minus b or N plus b vanishes, and the corresponding open-interval coordinate keeps the denominator positive.

Kushel and Zabreiko, Theorems 2–4, give the exterior-square spectral product formula under their ideal-space hypotheses and use the chamber reduction for the second associated integral kernel. https://arxiv.org/pdf/0812.0902

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.chamberAntisymmetricEquiv`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.continuedCauchyProductOp_intertwines`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.cubeMeasure_eq_sum`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.permute_cubeMeasure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/Exterior.signedExtension_ae`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundOperator](../CauchyCompoundOperator.md)
