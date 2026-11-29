# The sixth ordinary Casimir moment and weight-twelve residual at central charge 48

## Abstract

The sixth ordinary Casimir moment and weight-twelve residual at central charge 48

The weight-eleven vacuum coordinates and paired evaluations are adapted from lexa-ms, C48CasimirTrace.lean at 7f6ae0509112399e778a4d31e90b106e2aa3162d and cca48b01454.

The calculation uses the ordinary vacuum moment and weight-twelve vacuum projection from `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram` and `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection`. Work with the graded state-field and bilinear form hypotheses of those results, including the normalized vacuum, zero grade one, central charge 48, translation L₋₁, the Virasoro and odd primary mode adjoints, and a nondegenerate primary basis of size 42,987,519 for the residual calculation.

**Theorem 1.1 (The sixth ordinary moment on grade-three primaries).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.sixth_moment_on_primaries`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.sixth_moment_on_primaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the Casimir zero modes of weights 12−j on an embedded grade-three primary with coefficients choosing j from six, for 0≤j≤6. The result is minus the embedded primary. The Borcherds identity at indices (6, 5, −7) leaves only the grade-zero intermediate term, which the vacuum normalization and odd adjoint evaluate.

**Theorem 1.2 (The weight-twelve residual pairing on primaries).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_pair_on_primaries`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_pair_on_primaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the weight-eleven Casimir lies in its vacuum level. The zero mode of the weight-twelve Casimir minus its vacuum projection pairs on embedded primaries as −392718750 / 83156711 times their original pairing. Subtract the vacuum contribution from the sixth ordinary moment.

**Theorem 1.3 (Invariant bilinear square of the weight-twelve residual).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_square_of_trace_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_square_of_trace_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume an injective primary embedding, a grade-three conformal 11-design, and finite-dimensional nondegenerate ambient grades four through eleven. The residual pairs with itself as 46764556031250 / 230351. Its primary compression has scalar trace, its vacuum diagonal vanishes by orthogonality, and the weight-twelve trace defect gives the square.

**Theorem 1.4 (Nonzero primary Casimir residual).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_ne_zero_of_trace_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_ne_zero_of_trace_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses the residual is nonzero, since its invariant bilinear square is nonzero. It is a weight-twelve primary by the vacuum projection theorem.

**Theorem 1.5 (Grade three cannot be a conformal 12-design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.gradeThree_not_conformal_twelve_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.gradeThree_not_conformal_twelve_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the graded hypotheses, including the injective primary embedding and finite-dimensional nondegenerate grades four through eleven, a conformal 12-design would give an 11-design. Its projection of the primary residual would vanish by vacuum nondegeneracy and commutation with positive Virasoro modes. Its trace identity would then force the nonzero residual square to vanish.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_ne_zero_of_trace_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_pair_on_primaries`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.casimirResidualTwelve_square_of_trace_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.gradeThree_not_conformal_twelve_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram.sixth_moment_on_primaries`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram](C48CasimirOrdinaryGram.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram](C48CasimirOrdinaryGram.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
