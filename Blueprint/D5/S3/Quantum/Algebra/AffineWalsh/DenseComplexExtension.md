# Dense complex generation on the affine cell

## Abstract

One Gaussian-rational seed gives dense complex generation in the affine cell.

**Theorem 1.1 (One Gaussian-rational addition suffices for special unitary density).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/DenseComplexExtension.gaussian_rational_unitary_affine_generates_dense`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/DenseComplexExtension.gaussian_rational_unitary_affine_generates_dense` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The threefold product of the four-element field indexes the computational basis. The field elements 0, 1, u and u+1, with u² = u+1, have digit labels 0, 1, 2 and 3, respectively. Each invertible coordinatewise affine map acts by the forward permutation of basis vectors. Density refers to the subgroup generated using multiplication and inversion in the entrywise complex topology.

Use the real rotation R with cosine 3/5 and sine 4/5 on the ordered pair (0,0,0), (1,1,1). Let D be diagonal, with i at (0,0,1), −i at (0,0,u) and 1 elsewhere. Both matrices have determinant one. Their nontrivial actions are on disjoint coordinate pairs, so the Gaussian-rational product U = RD satisfies U⁴ = R⁴. The angle of R is an irrational multiple of π. Integer powers of R⁴ are dense on the rotation circle, so the closure contains R and then D = R⁻¹U.

Density for this particular real seed follows from `D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension.rational_seed_dense`. The continuous real-entry inclusion places the real special orthogonal group in the same closure.

For any two distinct coordinates a and b, choose a third coordinate k. A determinant-one signed permutation moves the two phases of D to a and k. Conjugating a real rotation in the (a,b) plane by that diagonal matrix and then by the real π/4 rotation gives opposite phases on a and b. A product of these matrices with one common pivot realizes every diagonal unitary of determinant one.

For a complex unitary V, the real and imaginary parts of the symmetric unitary VᵀV are commuting real symmetric matrices. Simultaneous diagonalization and diagonal square roots give a real orthogonal, diagonal unitary, real orthogonal factorization of V. If V has determinant one, signs from the outer factors can be incorporated into the diagonal factor, leaving all three factors of determinant one. All three belong to the closure. See Edelman and Jeong, Theorem 4.1, https://doi.org/10.1137/21M1416035 for the unitary factorization.

The identity addition leaves the generated subgroup and its closure inside the closed subgroup of matrices with real entries. D has nonreal entries, so one addition is minimal for this fixed representation. The intrinsic amplitude evolution law of the rational monoid algebra is a separate open problem.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/DenseComplexExtension.gaussian_rational_unitary_affine_generates_dense`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension.rational_seed_dense`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension](DenseRealExtension.md)
