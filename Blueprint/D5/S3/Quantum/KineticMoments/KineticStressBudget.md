# Common pressure trace for a prescribed kinetic stress difference

## Abstract

The principal stress differences determine the least common pressure trace.

**Theorem 1.1 (Sharp pressure trace for two nonnegative lists).**

Lean statement: `D5/S3/Quantum/KineticMoments/KineticStressBudget.pressure_trace_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/KineticMoments/KineticStressBudget.pressure_trace_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two nonnegative pressure lists with the same trace can have a prescribed difference precisely when the difference sums to zero and its absolute sum is at most twice the trace.

The positive and negative parts give the smallest feasible common trace. Distributing the extra trace equally across all coordinates gives a pair for every larger trace.

For symmetric particle stresses, use the eigenbasis of the prescribed difference. The diagonal entries of the two positive semidefinite pressures in that basis give the necessary lists, and diagonal matrices built from the witnesses give a sufficient pair. An independent replay checks pressure saturation, a periodic collisionless shear, and its linearized differential tide. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1893

## References

- Truth anchor: `D5/S3/Quantum/KineticMoments/KineticStressBudget.pressure_trace_iff`
