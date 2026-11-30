# The P48p Integral Norm Image

## Abstract

The integral fixed rows of the order-three P48p Paley action are exactly the integral cyclic norms.

**Theorem 1.1 (The integral fixed rows are exactly the integral cyclic norms).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be the Nebe–Sloane P48p Gram matrix and let F contain the norm-twelve frame rows. Right multiplication by P = GFᵀ gives the frame pairings. If S is the signed Paley action of (tu)², the catalogue action is A = PSF/12. The numerator is entrywise divisible by twelve, and AP = PS. The matrix A has exact order three and satisfies AGAᵀ = G.

Put N = I + A + A². The minor using rows 0 through 15 and columns 0 through 14 together with 16 has determinant −217100. Let B be its adjugate padded at the transposed index sets. Factoring the frame norm through the sixteen signed orbits reduces the check NBN = −217100 N to a 16-by-16 matrix identity. Since N² = 3N, the integral matrix R = B + 72367 I satisfies NRN = N.

An integral row v satisfies vA = v if and only if v = xN for an integral row x. If vA = v, then vN = 3v. Multiplying the splitting identity by v and cancelling 3 gives (vR)N = v. Conversely, A³ = I gives NA = A + A² + A³ = N, so every row xN is fixed by A.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image`
- Dependency: [D5/S3/VertexAlgebra/Lattice/Orbifold/P48qFixedRankCertificate](../P48qFixedRankCertificate.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pFrameProjectiveAction](P48pFrameProjectiveAction.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pSyndromeFrame](P48pSyndromeFrame.md)
