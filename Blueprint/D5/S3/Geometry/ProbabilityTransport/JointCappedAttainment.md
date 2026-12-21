# Attainment of capped readout loss

## Abstract

A finite cap gives a maximizing measure pair on compact support.

**Theorem 1.1 (An attained maximum for the measure relaxation).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment.exists_maximizing_capped_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment.exists_maximizing_capped_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a compact set on the real line, a readout continuous there, a nonnegative budget and a finite positive cap measure carried by the set. Consider two nonnegative measures carried by the set. They have equal masses and equal first moments. The removal is dominated by the cap, and the common mass is at most half the budget. The added readout minus the removed readout attains a maximum over these pairs.

The unused portion of the cap is a third positive measure. The sum of that measure and the removal equals the cap. All three measures lie in compact families with bounded mass. The cap equality and moment equalities define closed conditions there.

Bounded continuous extensions of time and readout preserve their integrals for measures carried by the compact set. Their integrals are continuous in the weak topology. The zero addition and removal make the feasible set nonempty, so the loss attains a maximum.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment.exists_maximizing_capped_pair`
