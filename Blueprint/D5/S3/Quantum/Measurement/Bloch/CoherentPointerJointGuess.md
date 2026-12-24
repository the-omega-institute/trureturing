# Optimal guessing contrast of a joint pointer readout

## Abstract

Joint pointer readout has an exact optimal guessing contrast.

**Theorem 1.1 (The transverse coordinate determines the optimal contrast).**

Lean statement: `D5/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess.coherent_pointer_joint_guess`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess.coherent_pointer_joint_guess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the planar coefficients (u,w) of a binary observable inside the unit disk. Describe the symmetrized four joint effects by two nonnegative scalar parts and two squared norm bounds. The unit-disk condition gives the admissible observable scale.

A proposed planar guess (x,y) is feasible exactly when the sum of its two distances to (u,w) and (−u,−w) is at most two. Projection onto the two unit directions with transverse coordinates w and −w bounds x. The upper bound is the nonnegative square root of one minus w squared and is attained.

If the maximum is positive, attaining it fixes the second guess component, the outcome correlation parameter, and the vertical correlation coefficient. The proof also constructs a joint measurement at the zero-contrast endpoint.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess.coherent_pointer_joint_guess`
