# First-transition survival in inverse-ordinate coordinates

## Abstract

A uniform quadratic approximation to the rescaled first-transition survival kernel.

**Theorem 1.1 (Uniform error over the window and all nonnegative thresholds).**

Lean statement: `D5/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel.scaled_survivalKernel_sub_quadratic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel.scaled_survivalKernel_sub_quadratic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real a, B, G, A, x and y with a > 0, G ≥ 1, x ∈ [0,A] and y ≥ 0, write w(t) = a√(1 + B²t²/G²). The absolute difference between G² max(1 − w(y)/w(x), 0) and (B²/2) max(x² − y², 0) is at most B⁴A⁴/(2G²). Both terms vanish when y ≥ x.

For y ≤ x the square-root ratio can be rationalized. With r(t) = √(1 + B²t²/G²), its scaled survival kernel is B²(x² − y²)/(r(x)(r(x)+r(y))). The denominator lies between 2 and 2(1 + B²x²/G²), which controls the difference of the two weights.

For a finite reference measure on [0,A], integrating the error against a measurable signed density bounded in absolute value by Δ multiplies the error bound by at most Δ times the reference mass. For the actual scaled inverse-ordinate law, the strict reference mass estimate at A+1 supplies a uniform large-G mass bound for the closed window. The limiting admissible signed profiles and the optimal recovery coefficient remain open.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel.scaled_survivalKernel_sub_quadratic_bound`
