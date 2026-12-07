# Reconstruction from two cubic Ward defects

## Abstract

Exact simultaneous recovery and residual decomposition for two commuting cubic unitary defects.

**Theorem 1.1 (Polynomial inverse and unique compatible reconstruction).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWardReconstruction.cubic_ward_reconstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWardReconstruction.cubic_ward_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be any complex unital star algebra, with Ring A, Algebra C A, StarRing A and StarModule C A. Let U,V be unitary, U cubed=V cubed=1 and UV=VU. Assume spectralProjection(U,1) spectralProjection(V,1)=0. Put a=1-U, b=1-V, D=star(a)a+star(b)b and G=(1/2)1-(1/18)D, with the given complex scalar action. Then GD=DG=1.

For every p,q in A, bp=aq if and only if there exists exactly one z in A with az=p and bz=q. Whenever bp=aq, the explicit element z=G(star(a)p+star(b)q) satisfies both equations. For arbitrary p,q define that same z and w=G(bp-aq). Then az+star(b)w=p and bz-star(a)w=q. Thus the pair splits exactly into the reconstructed pair (az,bz) and the complementary residual (star(b)w,-star(a)w).

The theorem joint_invariant_defect_spec gives the joint projection P=1-D/2+D squared/18. Substituting P=0 gives both inverse identities. Unitarity and the cubic relation give star(U)=U squared; commutation then gives the mixed adjoint commutations, and both defects are normal. Consequently D commutes with a,b and their adjoints. Multiplying the two residual equations by D cancels the cross terms, and G cancels D. Setting bp-aq=0 proves existence, while multiplying the normal equation by G proves uniqueness.

These statements use the faithful left regular action on A. They assume no dimension, norm, order or topology and assert no nonzero spectral sectors. In a Hilbert space realization the residual identity supplies the algebraic decomposition used in least squares. Norm bounds, endpoint attainment and identification with particular geometric cut operators require their additional representation and geometric hypotheses.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWardReconstruction.cubic_ward_reconstruction`
- Dependency: [D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact](CubicWeylProjectionContact.md)
