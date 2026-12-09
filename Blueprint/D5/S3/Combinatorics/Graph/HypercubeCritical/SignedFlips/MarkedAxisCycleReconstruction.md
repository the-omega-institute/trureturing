# Closed chains from their off-axis part

## Abstract

Contraction along a marked axis determines the closed chain from its part off that axis.

**Theorem 1.1 (Unique closed lift).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction.existsUnique_closed_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction.existsUnique_closed_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d and ε be contractions whose defining linear forms both take value one on e. The off-axis projection sends x to x − e · ε(x). For each b killed by ε, there is exactly one x killed by d with off-axis projection b.

The lift is b − e · d(b). The contraction identities prove it is closed and has the required projection. Applying d to the projection equation forces ε(x) = −d(b), which determines x.

In the cube exterior algebra, d is contraction by the sum coordinate functional and ε singles out one axis. The lift recovers all through-axis coefficients from the oriented boundary of the off-axis part.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction.existsUnique_closed_lift`
