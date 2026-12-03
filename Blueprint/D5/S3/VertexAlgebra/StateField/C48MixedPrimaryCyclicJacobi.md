# The cyclic mixed-primary obstruction at central charge 48

## Abstract

The cyclic mixed-primary obstruction at central charge 48

Let P, Q and R be the spaces in the weight-three, weight-four and weight-five primary channels of the local c = 48 OPE input H. Assume the vacuum pairing s and the product C are symmetric. Assume that translation is the conformal mode L₋₁, that positive Virasoro modes kill the embedded P, and that π₄ fixes the embedded Q and kills the conformal modes of ordinary index at most zero on every state. Write B and D for the exterior-square products and A₅(r,c) for the projection π₄((iR r)₃(iP c)) of the actual ordinary mode of index three.

**Theorem 1.1 (The cyclic identity for the projected weight-five modes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_jacobi`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_jacobi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every a, b and c in P, (131/75) · (C(B(a∧b),c) + C(B(b∧c),a) + C(B(c∧a),b)) = A₅(D(a∧b),c) + A₅(D(b∧c),a) + A₅(D(c∧a),b). Summing shifted_jacobi over the three cyclic orders cancels the weight-three action terms by symmetry of C. The wedge swaps and symmetry of C make each nested bracket term contribute with positive sign, giving 2 − 19/75 = 131/75.

**Theorem 1.2 (The kernel condition for finite linear combinations).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_bracket_sum_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_bracket_sum_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any index type, any finite subset t, arbitrary complex weights kᵢ and triples (aᵢ,bᵢ,cᵢ) in P, suppose the sum over i in t of kᵢ · (D(aᵢ∧bᵢ) ⊗ cᵢ + D(bᵢ∧cᵢ) ⊗ aᵢ + D(cᵢ∧aᵢ) ⊗ bᵢ) is zero in R ⊗ℂ P. Then the sum over i in t of kᵢ · (C(B(aᵢ∧bᵢ),cᵢ) + C(B(bᵢ∧cᵢ),aᵢ) + C(B(cᵢ∧aᵢ),bᵢ)) is zero in Q.

Apply the linear tensor lift of the bilinear map A₅ to the vanishing sum, substitute the cyclic identity, and cancel the nonzero complex scalar 131/75. The theorem gives a necessary constraint on the local mixed-primary data. Existence of an extremal holomorphic VOA of central charge 48 remains open.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_bracket_sum_eq_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi.cyclic_jacobi`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi](C48MixedPrimaryShiftedJacobi.md)
