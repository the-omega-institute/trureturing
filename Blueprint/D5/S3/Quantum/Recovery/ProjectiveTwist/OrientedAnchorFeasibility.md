# Exact oriented three-anchor feasibility

## Abstract

Exact oriented three-anchor feasibility

**Theorem 1.1 (The oriented anchor triangle fixes the only possible metric).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_candidate_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_candidate_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The intensity of the sum fixes the real off-diagonal coordinate. The imaginary oriented product is the determinant times the imaginary coordinate, allowing exact reconstruction on the positive determinant chart.

**Theorem 1.2 (The metric is positive on every nonzero complex spinor).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete two real squares. The remaining coefficient is the determinant divided by the first positive diagonal.

**Theorem 1.3 (Three exact residual checks certify the complete signed signature).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_feasibility_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_feasibility_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Once the first squared edge gives a positive determinant and the rank-two real-cycle relation holds, only the determinant and the other two squared edges need checking at the explicit candidate. The real oriented product then follows. No fourth-ray gauge or stationarity is claimed.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_candidate_unique`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_feasibility_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_positive`
