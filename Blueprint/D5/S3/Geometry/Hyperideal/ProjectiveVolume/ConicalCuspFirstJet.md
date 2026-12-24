# First derivative of the conical return

## Abstract

The unnormalized Lorentz screen of the regular conical return has an exact first derivative.

Wenlin Zhang derived the reflection formulas, the exact remainder for one pair, the first-order coefficients, the rotation conjugacy, and the regular cap calculation in commit 722675d883e933deb4ccc14c35fedb57f2338ae3. The projection theorem and derivative apply to the iterated local reflection pair.

**Theorem 1.1 (The screen reads the iterated physical reflection pair).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_screenAction`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_screenAction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The screen records tau times the time coordinate minus the first spatial coordinate, and the sum of the two remaining spatial coordinates. A pair applies the negative-face reflection first and the positive-face reflection second. If three minus tau squared is nonzero, repeating the pair projects to the corresponding power of the screen product at parameter one minus tau squared.

**Theorem 1.2 (The entrywise derivative at the cusp).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.actualScreenReturn_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.actualScreenReturn_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m pairs, the rational screen product at zero is the shear with lower-left entry four times m. The rational extension has a two-sided derivative at zero, with diagonal entries −4m², upper-right entry −2m, and lower-left entry −(16m³ + 2m)/3. The screen parameter is one minus tau squared. Both the value and the derivative use the unnormalized screen.

**Theorem 1.3 (The complementary axial coordinates are fixed).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_axialCoordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_axialCoordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each reflection fixes the time coordinate minus tau times the first spatial coordinate, and the difference of the other two spatial coordinates. The iterated pair preserves both.

**Theorem 1.4 (A rescaled screen gives a planar rotation).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.rotation_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.rotation_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a nonzero scale whose square is half the deformation parameter, the rescaled reflection pair is a rotation with cosine and sine from the double-angle formulas. The scale vanishes at the cusp.

**Theorem 1.5 (The regular axial pairing from the angle).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_cap_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_cap_pairing` (`✓ std3`). ∎

*Citation.* Sadayoshi Kojima and Yosuke Miyamoto (1991). *The smallest hyperbolic 3-manifolds with totally geodesic boundary*. DOI: [10.4310/jdg/1214446997](https://doi.org/10.4310/jdg/1214446997). URL: <https://doi.org/10.4310/jdg/1214446997>.

*Commentary.*

For the endpoints with coordinates (T, X, 0, V) and (T, X, 0, −V) in the axial chart, the left side is their negative Lorentz pairing. On the future unit sheet this equals the hyperbolic cosine of the distance between them. The cap plane and unit-norm equations force tau squared between one third and one. The pairing is the angle cosine divided by twice that cosine minus one.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.actualScreenReturn_hasDerivAt`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_axialCoordinates`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_screenAction`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_cap_pairing`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.rotation_conjugate`
