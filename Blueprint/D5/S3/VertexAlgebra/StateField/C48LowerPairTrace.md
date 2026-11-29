# Lower-grade pair traces at central charge 48

## Abstract

Lower-grade pair traces at central charge 48

Grade zero is the vacuum line and grade two is the conformal line. A symmetric complex bilinear form gives their generators norms 1 and 24. The primary-mode hypotheses give the Virasoro commutator on the vacuum and the signed invariant-form adjoint for each state. Each lower trace is the sum of the two ordered products through grade three.

**Theorem 1.1 (Two weight-three states).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightThree_lower_traces`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightThree_lower_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For weight-three primaries a and b, the grade-two trace is −3/4 times the pairing of a and b, and the grade-zero trace is −2 times that pairing. The raising modes act by creation on the vacuum and by three on the conformal generator. The adjoint gives the returning modes.

**Theorem 1.2 (Two weight-five states).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightFive_lower_traces`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightFive_lower_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both lower traces vanish for two weight-five primaries because the raising modes kill both lower generators.

**Theorem 1.3 (A weight-three and a weight-five state).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.mixed_lower_traces`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.mixed_lower_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both lower traces vanish for one weight-three and one weight-five primary. The weight-five raising mode kills each generator and its adjoint kills the return pairing in the other order.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.mixed_lower_traces`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightFive_lower_traces`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.weightThree_lower_traces`
- Dependency: [D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction](GradeThreeTraceReduction.md)
