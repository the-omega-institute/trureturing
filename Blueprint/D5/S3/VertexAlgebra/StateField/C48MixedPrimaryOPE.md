# The mixed primary OPE and a Jacobi rank obstruction at central charge 48

## Abstract

The mixed primary OPE and a Jacobi rank obstruction at central charge 48

Let P, Q and R denote the spaces of primaries of weights 3, 4 and 5. Write B and D for the alternating products from the exterior square of P to P and R, and s for the complex bilinear pairing on P. Modes use the convention that a_n is the coefficient of z^(-n-1). Let A(a) be the projected mode a_2 and E(r) the projected mode r_4, both acting on P.

**Definition 1.1 (Local conformal input).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.LocalOPE`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.LocalOPE` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a complex state-field vertex algebra, the local data specify maps from P, Q and R to the state space, the projection splitting the map from P, the conformal state, and the weight-four product. The assumptions give the mode-2, mode-1 and mode-0 OPE decompositions with their stated descendant coefficients, the primary-vacuum commutator, the translation and conformal-weight laws, and the projected vanishings for the normal product. The full integer Borcherds identity comes from the underlying state-field vertex algebra.

**Theorem 1.2 (The mixed 333 and 335 identity).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_ope`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_ope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For symmetric s, E(D(a∧b)) = [A(a), A(b)] − (2/25)A(B(a∧b)) − (3/8)W(a∧b), where W(a∧b)x = s(b,x)a − s(a,x)b. The (2,2,0) Borcherds specialization gives the three commutator terms. The (0,4,−1) specialization and the projected vanishings give the normal-product contribution 6A. The weight-four modes cancel by translation, and antisymmetrization removes the terms proportional to s(a,b). The vacuum descendant in the inner mode composition contributes the wedge correction.

**Theorem 1.3 (Injectivity of the wedge operator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.W_injective`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.W_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pairing W with s gives the negative of the determinant pairing on the exterior square. On a finite-dimensional P, nondegeneracy of s makes its exterior-square pairing nondegenerate, hence W is injective.

**Theorem 1.4 (Factorization through the Jacobi defect).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With J = commutator(A) − A∘B, the identity on decomposable wedges extends to (3/8)W = J + (23/25)A∘B − E∘D on the whole exterior square.

**Theorem 1.5 (The exterior-square rank obstruction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_bound`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite-dimensional P and R and symmetric nondegenerate s, rank J is at least binomial(dim P, 2) − dim P − dim R, with natural-number subtraction. The nonzero scalar multiple of W has full exterior-square rank. The other two maps in the factorization have ranks bounded by dim P and dim R, respectively.

**Theorem 1.6 (The bound at the extremal c = 48 multiplicities).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_c48`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_c48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With dim P = 42,987,519 and dim R = 8,463,511,703,277 as additional hypotheses, rank J is at least 915,499,818,703,125. These character multiplicities and the local conformal data are inputs. Existence of an extremal vertex operator algebra at central charge 48 remains open.

Gaiotto and Yin give extremal CFT background in Genus Two Partition Functions of Extremal Conformal Field Theories (arXiv:0707.3437). Tuite and Van discuss exceptional vertex operator algebras and the conjectural weight-three extremal case in On Exceptional Vertex Operator (Super) Algebras (arXiv:1401.5229). The mixed rank derivation is credited to GPT Pro via the broker, with independent verification by Codex.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.LocalOPE`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.W_injective`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_bound`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.jacobi_rank_c48`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_factorization`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE.mixed_primary_ope`
- Dependency: [D5/S3/VertexAlgebra/LatticeActualVertexAlgebra](../LatticeActualVertexAlgebra.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/BorcherdsPermutations](BorcherdsPermutations.md)
