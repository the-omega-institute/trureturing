# The single-meridian algebra and the global orbit sums

## Abstract

Algebra of the meridian commutant and a basis of the global commutant

**Theorem 1.1 (The single-meridian commutant).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational operators commuting with one meridian are isomorphic as a rational algebra to a product of two four-by-four rational matrix algebras. Addition and multiplication in the product are componentwise. The meridian flips the first corner bit in both copies. A commuting matrix has equal diagonal blocks and equal off-diagonal blocks. Their sum and difference are its matrices on the two sign spaces. Taking half the sum and half the difference recovers the original blocks.

**Theorem 1.2 (The eight orbit sums and their multiplication).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.global_orbit_sum_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.global_orbit_sum_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full simultaneous corner-permutation commutant has a rational basis indexed by an ordered pair of copy labels and the choice of equal or distinct corners. For each pair, the basis matrices are the corresponding copy matrix unit tensored with the identity I or the distinct-corner matrix K. The corner identity is K squared equals 3I plus 2K. Two changes of corner have three intermediate corners when they return to their starting corner and two when they reach a different corner.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.cone_commutant_alg_equiv`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.global_orbit_sum_basis`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](../ConeAddressCommutants.md)
