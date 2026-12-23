# Quadratic recoil on the momentum ladder

## Abstract

Quadratic recoil of a bilateral shift converges strongly and has maximal norm defects at arbitrarily small angles.

**Theorem 1.1 (Strong convergence and maximal norm defects).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/QuadraticRecoilConvergence.recoil_topology`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/QuadraticRecoilConvergence.recoil_topology` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic phase multiplies the nth momentum component by exp(i times theta times n squared), with reversal of theta giving its inverse. The bilateral shift sends momentum n to n plus one. The difference of the conjugated shift and bare shift applies the coefficient exp(i times theta times (2n plus one)) minus one before the shift.

For each fixed vector the squared defect amplitudes tend to zero at every fixed momentum. Four times the squared original amplitudes dominate the squared defect amplitudes and form a summable sequence. Dominated convergence gives convergence in Hilbert norm.

At angle pi divided by (2j plus one) the coefficient at momentum j is minus two. All coefficients have absolute value at most two. The diagonal norm identity and shift isometry give exact operator norm two at that angle, while the angles tend to zero.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/QuadraticRecoilConvergence.recoil_topology`
- Dependency: [D5/S3/Observer/Approximation/ReadoutUpdateCommutatorFactorization](../../../Observer/Approximation/ReadoutUpdateCommutatorFactorization.md)
