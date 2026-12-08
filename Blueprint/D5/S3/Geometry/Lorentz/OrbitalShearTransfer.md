# Orbital recoil and cross shear

## Abstract

Fixing orbital recoil and the momentum magnitude restricts the cross-shear amplitude.

**Theorem 1.1 (Realizable orbital charge and cross shear).**

Lean statement: `D5/S3/Geometry/Lorentz/OrbitalShearTransfer.orbital_shear_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/OrbitalShearTransfer.orbital_shear_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the squared transverse momentum magnitude. One momentum component gives the orbital transfer after division by the separation of the vertices. The product of the two components gives the normalized cross shear.

The first component squared can be recovered by subtracting the normalized charge squared from the total. Thus the squared shear is the charge squared times that difference. Conversely, divide the signed shear by the charge when the charge is nonzero. At zero charge the shear vanishes and a square root supplies the remaining momentum component.

The two-vertex replay applies this algebra to a positive worldline source that includes the complementary recoil legs. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2022

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/OrbitalShearTransfer.orbital_shear_iff`
