# The kernel of spherical monodromy

## Abstract

The kernel of spherical monodromy

**Theorem 1.1 (The projected fundamental group is the monodromy kernel).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel.regular_frame_cover_realizes_holonomy_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel.regular_frame_cover_realizes_holonomy_kernel` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Quantum Geometry, spherical development of the eight-octant Klein bottle*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7425087033>.

*Commentary.*

Postcompose each developing frame by the same even signed permutation of the coordinate axes. The translations preserve the edge identifications and project to the identity on the bottle. On the reference fiber they carry the initial frame to every other frame. If a loop fixes the initial frame, uniqueness of lifted paths implies that it fixes all its translations. A loop is in the image of the pointed fundamental group of the frame cover exactly when its lift at the initial frame closes. This identifies the image with the kernel of the full monodromy action.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel.regular_frame_cover_realizes_holonomy_kernel`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover](SphericalPuncturedCover.md)
