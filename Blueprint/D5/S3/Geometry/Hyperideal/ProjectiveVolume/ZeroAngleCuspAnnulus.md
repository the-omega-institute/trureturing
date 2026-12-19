# Cusp geometry of the ideal octahedron

## Abstract

The ideal octahedron has an exact local cusp return and sharp adjacent horoball cutoff.

The starting coordinate calculation is due to Wenlin Zhang in pull request #43127. Use Lorentz coordinates (t,x,y,z) with height q=t−x and screen coordinates U=y+z and V=y−z.

**Theorem 1.1 (The face inequalities cut out a square below height one).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square` (`✓ std3`). ∎

*Citation.* Norman Do, Connie On Yu Hui, and Jessica S. Purcell (2025). *Volume bounds for hyperbolic rod complements in the 3-torus*. DOI: [10.2140/pjm.2025.339.167](https://doi.org/10.2140/pjm.2025.339.167). URL: <https://doi.org/10.2140/pjm.2025.339.167>.

*Commentary.*

On the Lorentz unit sheet, assume 0<q<1. The four face inequalities at the ray (1,1,0,0) and the four strict opposite-face inequalities hold exactly when |U| and |V| are at most q. The coordinate width in either direction is 2q.

The frozen ConicalCuspFirstJet screen and axial formulas at parameter one give the unfolded return. Apply the negative-face reflection first in each of n pairs. The return preserves q and V and adds 4nq to U. Each face normal pairs to zero with the null vector (1,1,0,0), so each reflection fixes the vector itself. On the unit sheet at 0<q<1, the ratio of displacement to coordinate width is 2n.

**Theorem 1.2 (Adjacent open horoballs meet exactly above the product cutoff).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_horoballs_overlap_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_horoballs_overlap_iff` (`✓ std3`). ∎

*Citation.* Roman Prosanov (2020). *Ideal polyhedral surfaces in Fuchsian manifolds*. DOI: [10.1007/s10711-019-00480-y](https://doi.org/10.1007/s10711-019-00480-y). URL: <https://doi.org/10.1007/s10711-019-00480-y>.

*Commentary.*

On the future unit sheet take positive cutoffs A and B on t−x and t−y. There is a point strictly below both cutoffs exactly when 2AB>1. The forward direction uses the identity 2(t−x)(t−y)−1=(t−x−y)²+z². For the reverse direction take a between 1/(2B) and A, then set b=1/(2a) and use the point (a+b,b,a,0).

**Theorem 1.3 (The cutoff boundary has one explicit contact point).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_contact`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_contact` (`✓ std3`). ∎

*Citation.* Roman Prosanov (2020). *Ideal polyhedral surfaces in Fuchsian manifolds*. DOI: [10.1007/s10711-019-00480-y](https://doi.org/10.1007/s10711-019-00480-y). URL: <https://doi.org/10.1007/s10711-019-00480-y>.

*Commentary.*

If A,B>0 and 2AB=1, the future unit point (A+B,B,A,0) is the unique common point of the bounding horospheres. The squared terms in the product identity both vanish there, placing it on the edge between the two rays.

The antipodal levels are t−x and t+x. Their product on the unit sheet is 1+y²+z². If t−x>0 and each level is strictly below a cutoff at most one, their product is strictly below one, which is impossible.

The attachment to the finite edge-star carrier, the metric quotient and positive-angle gluing remain separate geometric obligations.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_contact`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_horoballs_overlap_iff`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square`
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet](ConicalCuspFirstJet.md)
