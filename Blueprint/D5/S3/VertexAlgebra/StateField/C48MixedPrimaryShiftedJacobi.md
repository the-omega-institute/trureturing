# The shifted Jacobi identity for the weight-five primary coupling at central charge 48

## Abstract

The shifted Jacobi identity for the weight-five primary coupling at central charge 48

Use ordinary modes, so a_n is the coefficient of z^(-n-1). Let P, Q and R denote the spaces of primaries of weights 3, 4 and 5. Let π₄ fix the embedded Q and kill negative Virasoro descendants. The local self-OPE gives B and D on the exterior square of P, the symmetric product C on P × P, and the descendant coefficients. Translation is L₋₁, and positive Virasoro modes annihilate the embedded P.

**Theorem 1.1 (The weight-five coupling on decomposable wedges).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write A_a(q) = π₄(a₂q). The projected mixed mode π₄(D(a∧b)₃c) equals ½(A_a(C(b,c)) − A_b(C(a,c))) + C(a,B(b∧c)) − C(b,B(a∧c)) − (19/75) C(B(a∧b),c). The (2,1,0) Borcherds coefficient is antisymmetrized in a and b, cancelling the symmetric vacuum and C terms on the iterate side.

The primary Virasoro commutator and vacuum creativity give 8∂a on both grade-four vacuum insertions and 5∂b on the grade-three insertion. Their projections vanish. In the normal product (L₋₂u)₃c, projection kills the negative Virasoro terms and the highest-weight law leaves only the translation and weight terms, which contribute 2C(u,c) and 3C(u,c). The translated state ∂²u contributes 6C(u,c). The iterate coefficient on C(B(a∧b),c) is therefore 5 · (8/75) + 6 · (3/25) − 1 = 19/75.

**Theorem 1.2 (Factorization on the exterior square).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend the alternating lower-weight expression linearly to the full exterior square of P. The resulting map to Hom(P,Q) is D followed by the actual projected mode r ↦ (c ↦ π₄(r₃c)). Equality follows on decomposable wedges from the shifted Jacobi identity.

**Theorem 1.3 (Vanishing on the kernel of D).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.ker_le_ker_shiftedJacobiTensor`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.ker_le_ker_shiftedJacobiTensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every element of the exterior square annihilated by D also annihilates the explicit lower-weight tensor. This applies to arbitrary linear combinations of wedges.

Tuite and Van give the ordinary-mode conventions and commutator identities in On Exceptional Vertex Operator (Super) Algebras (arXiv:1401.5229, §2). The shifted coefficient and its primary projection were derived by GPT Pro via the broker and independently checked by Codex.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.ker_le_ker_shiftedJacobiTensor`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi_factorization`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE](C48MixedPrimaryOPE.md)
