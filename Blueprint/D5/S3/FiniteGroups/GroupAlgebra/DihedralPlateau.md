# The dihedral plateau at zero probe contrast

## Abstract

A pentagon kernel realizes the exact real overlap interval for equal probe readings and unit order discrepancy.

**Definition 1.1 (Displacement profile on the order-ten dihedral group).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDisplacement`

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDisplacement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The profile is one at the identity, t at the two unit rotations, and zero at all other rotations and all reflections.

**Definition 1.2 (Dihedral kernel from the displacement).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel`

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry at x and y is the profile at x⁻¹y. The definitions of the profile and the kernel require only zero and one in the coefficient type.

**Theorem 1.3 (Positive semidefiniteness of both coset blocks).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_posSemidef_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_posSemidef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index the two cosets by two copies of Fin 5. The kernel has zero cross entries and the same pentagon circulant on each diagonal block. Over a linearly ordered commutative ring with strict ordered-ring laws and trivial star, its exact PSD test is 0 ≤ 1 + 2t and t² + t ≤ 1. `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff`

**Theorem 1.4 (Explicit rotation and reflection witness).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same ring hypotheses, 0 ≤ t and t² + t ≤ 1 suffice. Take g to be the unit rotation and h the chosen reflection. The kernel is PSD, normalized at the identity, entrywise nonnegative, and left- and right-translation invariant. Its readings are K(1, g) = t, K(1, h) = 0, K(g, h) = 0, K(gh, hg) = 0, and K(h⁻¹(gh), g²) = 0. This statement also applies to rational coefficients.

**Theorem 1.5 (Exact real interval on the fixed dihedral group).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_dihedralGroupKernel_plateau_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_dihedralGroupKernel_plateau_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, there exist a kernel on the order-ten dihedral group and group elements g and h satisfying the stated PSD, normalization, nonnegativity, translation and reading conditions exactly when 0 ≤ t ≤ (√5 − 1)/2. Both endpoints are attained.

**Theorem 1.6 (Exact real interval with the group allowed to vary).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_groupKernel_plateau_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_groupKernel_plateau_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Allowing an arbitrary group as a witness gives the same interval. Whole-group PSD supplies PSD on (g, g², h⁻¹(gh), h⁻¹(gh)g), including coincident words. At K(gh, hg) = 0 the signed determinant gives t² ≤ (1 − t)(1 − m), where m = K(h⁻¹(gh), g²). The determinant theorem also supplies t ≤ 1. The local sign m ≥ 0 then gives t² + t ≤ 1 and the upper endpoint (√5 − 1)/2, including when t is negative. The local sign K(1, g) ≥ 0 supplies the lower endpoint. The fixed dihedral kernel supplies every permitted t with entrywise nonnegativity and both probe readings zero. `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_dihedralGroupKernel_plateau_iff`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.exists_groupKernel_plateau_iff`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_plateau`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDihedralKernel_posSemidef_iff`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.pentagonDisplacement`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff`
- Dependency: [D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder](GroupKernelOrder.md)
- Dependency: [D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant](PentagonCirculant.md)
