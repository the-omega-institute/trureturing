# The shifted Jacobi identity for the weight-five primary coupling at central charge 48

## Abstract

The shifted Jacobi identity for the weight-five primary coupling at central charge 48

Use ordinary modes, so a_n is the coefficient of z^(-n-1). Let P, Q and R denote the spaces of primaries of weights 3, 4 and 5. Let π₄ fix the embedded Q and kill negative Virasoro descendants. Assume the local self-OPE input at c = 48, which supplies B and D on the exterior square of P, the product C on P × P, and the descendant coefficients. Assume that the vacuum pairing s and the product C are symmetric. The grade labels describe the projected channels. Translation is L₋₁, and positive Virasoro modes annihilate the embedded P.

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

A necessary condition for this factorization is that the explicit lower-weight tensor vanishes on the kernel of D. This applies to arbitrary linear combinations of wedges.

**Theorem 1.3 (Diagonal vanishing of the projected action).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the local OPE, translation and highest-weight laws above, and let π₄ fix Q and kill the images of all ordinary conformal modes of index at most zero. For every a in P, A_a(C(a,a)) = 0.

Write U = A_a(C(a,a)) and p_j = π₄((a_j a)_(3−j) a). Projected skew symmetry leaves only its untranslated term, giving p₁ = −U and p₂ = 0 by the two projected product formulas on the diagonal. The (2,1,0) and (1,2,0) Borcherds coefficients give U = p₀ + 2p₁ and −U = p₀ + p₁. Their difference gives 3U = 0.

**Theorem 1.4 (Vanishing of the symmetric part).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_symmetric`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the diagonal theorem's hypotheses, assume also that C is symmetric. For every a, b and c in P, A_a(C(b,c)) + A_b(C(c,a)) + A_c(C(a,b)) = 0. Evaluating the diagonal identity on the triple sum, subtracting the evaluations on pairwise sums, and adding the three single evaluations leaves twice this cyclic sum.

Tuite and Van give the ordinary-mode conventions and commutator identities in On Exceptional Vertex Operator (Super) Algebras (arXiv:1401.5229, §2). The shifted coefficient and its primary projection were derived by GPT Pro via the broker and independently checked by Codex.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_diagonal`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_action_symmetric`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi_factorization`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE](C48MixedPrimaryOPE.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/SkewSymmetry](SkewSymmetry.md)
