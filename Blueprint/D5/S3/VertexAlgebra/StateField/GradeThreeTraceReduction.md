# Borcherds reduction of the grade-three two-zero-mode trace

## Abstract

Borcherds reduction of the grade-three two-zero-mode trace

Use ordinary modes, with index j denoting the coefficient of z^(-j-1). A weight-h state acts from grade d to grade e by its mode of index h+d-e-1. The grading respects these shifts and has zero negative grades.

**Theorem 1.1 (Finite trace reduction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a have positive integral weight h and b have integral weight k. Assume grade one is zero and grades zero, two and three are finite dimensional. The Borcherds specialization at (h−1, k, −1) gives the sum of grade-three one-point traces of a_(i−1)b for i from zero to h−1, weighted by binomial(h−1, i). The grade-three trace of the ordered product of the two zero modes is this sum minus the two ordered rectangular products traced on grade two and minus their counterparts on grade zero. Negative grades truncate both mode sums. Grade one removes its terms and cyclicity moves the rectangular products to the lower grades.

**Theorem 1.2 (Coefficientwise ordinary torus trace reduction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_torus`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_torus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a and b be homogeneous states of weights h > 0 and k ≥ 0 in a complex state-field vertex algebra with the grading above. Assume both weights are integers and every nonnegative grade is finite dimensional. For each grade N ≥ 0, write T_N(c) for the trace of the ordinary zero mode of c on grade N. The trace of the zero mode of a composed with the zero mode of b on grade N is the sum of binomial(h−1, i) T_N(a_(i−1)b) over 0 ≤ i < h, minus the sum of [binomial(h−1+s, j) − binomial(h−1−s, j)] T_(N−rs)(a_j b) over 1 ≤ s ≤ N, 1 ≤ r ≤ floor(N/s), and 0 ≤ j < h+k. Here the binomials with integer upper argument are generalized binomial coefficients. This repository derivation by lexa-ms uses the ordinary Borcherds iterate and commutator identities and trace cyclicity across grades.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_grade_three`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.two_zero_mode_trace_torus`
- Dependency: [D5/S3/VertexAlgebra/LatticeActualVertexAlgebra](../LatticeActualVertexAlgebra.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/BorcherdsPermutations](BorcherdsPermutations.md)
