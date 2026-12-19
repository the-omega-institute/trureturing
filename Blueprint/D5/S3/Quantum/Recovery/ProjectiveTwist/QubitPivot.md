# One oriented triangle transports physical qubit phase data

## Abstract

One oriented triangle transports physical qubit phase data

**Theorem 1.1 (One maximal pivot and all pair probabilities give every ordered triangle).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input consists of two actual families of normalized complex two-component spinors, not raw target quotient entries. Equal squared overlaps give equal real Bloch Gram matrices. A mixed three-by-three minor factors as sixteen times the product of the two imaginary Bargmann cycles. Therefore matching one oriented triangle with maximal principal minor supplies all the other imaginary parts; when the maximal minor vanishes the two families have real triangles. In both cases the pair table fixes the real parts. This includes orthogonal pairs and does not assume stationarity.

**Theorem 1.2 (A maximal principal minor does not amplify the oriented readout).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.pivot_noAmplification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.pivot_noAmplification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The absolute mixed minor is bounded above by the chosen principal minor. Thus exact transport at fixed pair data has multiplier of magnitude at most one for a nonzero pivot. This is not a bound under perturbations of the pair data.

**Theorem 1.3 (Metric-induced pair data can be supplied by intensities and wedges).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.wedge_adapter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.wedge_adapter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the physical qubit overlap is the normalized metric overlap and the unnormalized squared magnitude obeys the metric Cauchy–Binet identity, its Bloch dot equals one minus twice the metric determinant times the squared input wedge divided by the intensity product. The Cauchy–Binet premise is supplied separately; this theorem does not assert target realizability.

**Theorem 1.4 (An untested Hermitian table can preserve the anchor but fail positivity).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.nonphysical_sign_flip_guard`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.nonphysical_sign_flip_guard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Flipping a single Hermitian edge outside the checked triangle keeps all pair magnitudes and that triangle, but sends the displayed unnormalized principal determinant from zero to minus four. Physical realization or an independent positive rank-two gate is essential; the robust general gauge test is unchanged.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.nonphysical_sign_flip_guard`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.pivot_noAmplification`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.wedge_adapter`
