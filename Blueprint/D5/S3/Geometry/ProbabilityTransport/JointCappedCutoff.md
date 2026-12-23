# Weighted cutoffs for capped two-moment loss

## Abstract

A weighted cutoff gives the attained affine certificate at each fixed slope for capped two-moment loss.

**Theorem 1.1 (Fixed-slope cutoff and attained global minimum).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff.exists_primal_cutoff_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff.exists_primal_cutoff_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a nonempty finite family of labelled real times with real readouts, nonnegative baseline masses, and a nonnegative absolute-cost budget. At a fixed slope, subtract the slope times time from each readout. Each deficit is its difference below the largest resulting readout.

For a nonnegative cutoff, the canonical intercept is the largest adjusted readout minus half the cutoff, and the budget multiplier is half the cutoff. The cost is half the budget times the cutoff plus the sum of the baseline masses times the positive excesses of the deficits above that cutoff. The canonical certificate attains the fixed-slope minimum precisely when the weight of the deficits strictly above the cutoff is at most half the budget, and either the cutoff is zero or the weight at or above it is at least half the budget.

Such a cutoff exists for every slope. Minimizing its cost over slopes attains the maximum of the original pairing, with both moments conserved, all updated masses nonnegative, and the absolute cost within budget.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff.exists_primal_cutoff_dual`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedDual](JointCappedDual.md)
