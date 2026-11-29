# Ordinary Casimir crossing and the primary Gram identity at central charge 48

## Abstract

Ordinary Casimir crossing and the primary Gram identity at central charge 48

The ordinary Gram and its lower-product consequence are due to lexa-ms, C48CasimirTrace.lean at 9799aa3c151cac0b3bf51e28dd852ad643a09bce.

The crossing calculation uses the indexed vacuum words, their spanning theorem and the Ward pairings from `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection`. The weight-eight vacuum membership premise can be supplied by `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum` or by the weight-eight case of `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve`.

**Definition 1.1 (The nine ordinary Casimir scalars).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossingVacuumScalar`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossingVacuumScalar` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex external weight p, the table records the scalar polynomials for Casimir weights zero through eight in increasing order. The entries at weights zero and one are −42,987,519 and zero, respectively.

**Theorem 1.2 (Casimir zero-mode pairings through weight eight).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossing_vacuum_casimir_pair`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossing_vacuum_casimir_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a primary basis of size 42,987,519 and that the weight-eight Casimir lies in its vacuum level. For each Casimir weight j from zero through eight, insert its mode j−1 on a highest-weight vector x with L₀x=px and pair with a highest-weight vector y. This gives crossingVacuumScalar p j times the pairing of x with y. The vacuum Gram rows certify each projection, and the paired Borcherds iterate evaluates its words.

**Definition 1.3 (The fourth crossing scalar).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fourth scalar is −p(27737p³−249633p²+749611p−750810)/72.

**Theorem 1.4 (Nonvanishing of the fourth scalar).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each integral external weight p≥4 the fourth scalar is nonzero. Writing p=4+n gives a cubic with positive coefficients and positive constant term inside the factor −p/72.

**Theorem 1.5 (The ordinary Gram at every integral weight at least four).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_ordinary_gram`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_ordinary_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same vacuum membership and basis size hypotheses, take x in grade p≥4 with L₀x=px and take x and y killed by all positive Virasoro modes. Sum the pairings of the dual-basis and basis lowering modes on x and y into grades 3≤k<p, with coefficient (p−k)² at grade k. The result is minus the fourth crossing scalar times the pairing of x with y. The Borcherds relation at indices (4, 3, −3) gives the fourth moment, and the odd primary adjoint gives the minus sign.

**Theorem 1.6 (Lower products detect every primary in the tested subspace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_lower_product_orthogonal_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_lower_product_orthogonal_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a subspace of grade p≥4 on which L₀ acts by p, all positive Virasoro modes vanish, and the restricted form is nondegenerate, a vector orthogonal to all products of basis primaries with states in grades 3≤k<p is zero. The adjoint identifies these orthogonality tests with the summands of the ordinary Gram, and the fourth scalar is nonzero.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_lower_product_orthogonal_eq_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.all_weight_ordinary_gram`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossingVacuumScalar`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.crossing_vacuum_casimir_pair`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.fourthCrossingScalar_ne_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
