# Common positive density for a prescribed stress difference

## Abstract

The half difference gives the sharp shared density for two symmetric stress branches with zero energy current.

**Theorem 1.1 (Sharp density for two future-cone preserving stresses).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion.common_density_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion.common_density_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A stress with zero energy current preserves the future cone when its density is nonnegative and its spatial action has Euclidean operator norm at most that density. The proof tests each spatial velocity by adjoining its length as the time component of a null vector.

The norm of the difference of two such actions is at most twice the common density. Taking half the prescribed difference and its negative realizes the bound.

The independent replay uses the criterion pointwise for a trace-free conserved shear on flat spacetime. A compact spatial density shared by both branches cancels in their linearized tidal contrast. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1880

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion.common_density_iff`
