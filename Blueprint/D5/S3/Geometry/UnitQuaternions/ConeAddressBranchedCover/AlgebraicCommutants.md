# The single-meridian algebra

## Abstract

The rational algebra commuting with a single meridian

**Theorem 1.1 (The single-meridian commutant).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational operators commuting with one meridian are isomorphic as a rational algebra to a product of two four-by-four rational matrix algebras. Addition and multiplication in the product are componentwise. The meridian flips the first corner bit in both copies. A commuting matrix has equal diagonal blocks and equal off-diagonal blocks. Their sum and difference are its matrices on the two sign spaces. Taking half the sum and half the difference recovers the original blocks.

For the full simultaneous corner action, the eight published entry coordinates identify the rational orbit-sum basis. Each copy matrix unit is tensored with the identity I for equal corners or the matrix K for distinct corners. The averaging projector A in the published full-holonomy algebra has every entry equal to one quarter. Thus K = 4A − I, and A squared equal to A gives K squared equal to 3I plus 2K.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](../ConeAddressCommutants.md)
