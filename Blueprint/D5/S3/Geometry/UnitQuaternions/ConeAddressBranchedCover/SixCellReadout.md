# The six address masses are invariant under simultaneous corner relabeling

## Abstract

The six address masses are invariant under simultaneous corner relabeling

**Theorem 1.1 (Frame invariance of the six masses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_frame_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_frame_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same corner permutation acts on both endpoints. It preserves whether the sides match and whether the corner labels match, and the induced permutation of ordered cells preserves the total weight.

**Theorem 1.2 (A nonzero denominator gives total mass one).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_normalize`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_normalize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six classes partition the 64 ordered cells. Dividing each class total by the nonzero total squared norm gives mass one. Both cross-side directions are counted.

**Theorem 1.3 (Rational positive definite states span the normalization hyperplane).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.six_masses_affine_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.six_masses_affine_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six rational positive definite states exhibit independent changes in the address masses. Their affine combinations give every normalized vector. The normalization identity confines all readouts and their affine combinations to that hyperplane.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_frame_invariant`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_normalize`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.six_masses_affine_span`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](../ConeAddressCommutants.md)
