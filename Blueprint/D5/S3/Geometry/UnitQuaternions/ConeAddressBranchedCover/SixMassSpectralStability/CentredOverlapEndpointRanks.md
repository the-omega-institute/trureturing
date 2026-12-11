# Density ranks at the centred overlap endpoints

## Abstract

Density ranks at the centred overlap endpoints

**Theorem 1.1 (Exact ranks of eight-address densities).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.centred_overlap_endpoint_density_ranks`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.centred_overlap_endpoint_density_ranks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a physically attainable set of readings with positive side masses x and y, cross mass z = 2√(xy), and equal-corner shares α, β and γ. At equality (γ − 1/4)² = (α − 1/4)(β − 1/4), the rank is one when min(α, β) = 1/4 or α ≠ β. When α = β > 1/4 and γ = α, the possible ranks are 1, 2, 3 and 4. When α = β > 1/4 and γ = 1/2 − α, the possible ranks are 1 and 2.

For the rank bounds, the two normalized four-corner frames have a common positive operator with the same rank as the density. Equality in the centred Hilbert–Schmidt bound relates the two families by an affine formula.

A continuous tensor product of real planar rotations realizes the upper endpoint at each rank. Exchanging the two corner populations gives rank one at the lower endpoint. Opposite signed row pairs give rank two there. The resulting Gram matrices have positive trace and can be normalized while preserving the ranks and the six readings.

**Theorem 1.2 (A rank-one state with prescribed unequal corner shares).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.unequal_centred_endpoint_example`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.unequal_centred_endpoint_example` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Side masses of one quarter and a cross mass of one half admit a state with equal-corner shares one third, seven twelfths and five twelfths. Conditional corner populations of (1/2, 1/6, 1/6, 1/6) and (3/4, 1/12, 1/12, 1/12) give a rank-one witness. Every state with these readings has rank one.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.centred_overlap_endpoint_density_ranks`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks.unequal_centred_endpoint_example`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability](../SixMassSpectralStability.md)
