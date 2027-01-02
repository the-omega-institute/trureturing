# Completely positive zero-face dimension lower bound

## Abstract

CopositiveZeroFaceDimension

Actual finite nonnegative Gram matrices and protected copositive forms. A coordinate basis of zero rays and an independent off-diagonal witness give a literal lower bound on the dimension of the zero-face span. The finite classification of order-six copositive extreme rays and maximal-face reduction are in the written proof.

**Theorem 1.1 (outerIsCP).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerIsCP`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerIsCP` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonnegative vector gives an actual one-column completely positive Gram matrix.

**Theorem 1.2 (pairingOuter).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.pairingOuter`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.pairingOuter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal matrix entry pairing with the rank-one Gram is the quadratic form.

**Theorem 1.3 (outerMemZeroFace).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerMemZeroFace`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerMemZeroFace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative zero contributes its actual outer product to the completely positive zero face.

**Theorem 1.4 (compatibleZero).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleZero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two compatible nonnegative zeros of the protected copositive form have a nonnegative zero sum.

**Theorem 1.5 (congruenceOuter).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.congruenceOuter`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.congruenceOuter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Congruence carries the actual outer product to the outer product of the transformed vector.

**Theorem 1.6 (coordinateFamilyIndependent).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.coordinateFamilyIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.coordinateFamilyIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinate basis rays and an additional ray with a nonzero off-diagonal coordinate product have independent outer forms.

**Theorem 1.7 (dimensionLower).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.dimensionLower`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.dimensionLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The span of the actual zero face has dimension at least the vector dimension plus one under these witness hypotheses.

**Theorem 1.8 (compatibleDimensionLower).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleDimensionLower`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleDimensionLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A compatible pair in a spanning coordinate zero basis yields that dimension bound.

## References

- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleDimensionLower`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleZero`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.congruenceOuter`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.coordinateFamilyIndependent`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.dimensionLower`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerIsCP`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerMemZeroFace`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.pairingOuter`
- Dependency: [D5/S3/LinearAlgebra/Copositive](Copositive.md)
