# Borcherds reduction of the grade-three two-zero-mode trace

## Abstract

Borcherds reduction of the grade-three two-zero-mode trace

Use ordinary modes, with index j denoting the coefficient of z^(-j-1). A weight-h state acts from grade d to grade e by its mode of index h+d-e-1. The grading respects these shifts and has zero negative grades.

**Theorem 1.1 (The homogeneous one-point trace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.zeroModeTrace_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.zeroModeTrace_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a state of weight h, the linear trace readout at h agrees with the trace on grade three of its restricted zero mode. The left inverse used to extend the readout to arbitrary states gives the same answer on homogeneous states.

**Theorem 1.2 (Finite trace reduction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a have positive integral weight h and b have integral weight k. Assume grade one is zero and grades zero, two and three are finite dimensional. The Borcherds specialization at (h−1, k, −1) gives the sum of grade-three one-point traces of a_(i−1)b for i from zero to h−1, weighted by binomial(h−1, i). The grade-three trace of the ordered product of the two zero modes is this sum minus the two ordered rectangular products traced on grade two and minus their counterparts on grade zero. Negative grades truncate both mode sums. Grade one removes its terms and cyclicity moves the rectangular products to the lower grades.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.zeroModeTrace_eq`
- Dependency: [D5/S3/VertexAlgebra/LatticeActualVertexAlgebra](../LatticeActualVertexAlgebra.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/BorcherdsPermutations](BorcherdsPermutations.md)
