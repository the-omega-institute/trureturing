# Midpoint measurements on two Pauli axes

## Abstract

Four spin-filter order differences constrain the eigenstate errors of a fixed channel.

**Theorem 1.1 (Two-axis slope, bias and error bounds).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint.midpoint_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint.midpoint_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of two axes let a be the response slope and b the bias. Assume a common real boost strength beta in [3/4,1). On each axis both absolute residuals between a and (1−b²)/(1±beta b) are at most e, with e at most 1/4. Assume |a|+|b|≤1 on each axis and a² plus the sum of the two squared biases at most one for each slope.

Each slope is at least 1−e, each absolute bias is at most e, and each worst Pauli eigenstate error (1−a+|b|)/2 is at most e. The sum of squared biases forces one bias into [−3/4,3/4]. The favorable denominator gives a lower bound on its slope. The coupled ball constraint then forces both biases into that interval.

The scalar constraints describe affine Pauli responses of the same reduced channel in both filter orderings. The two signed residuals are the midpoint expectation differences divided in magnitude by the calibrated boost strength. A laboratory implementation uses the accepted outcome of a conditional filter with Pauli axis fixed on each trial.

Matrix replay https://github.com/the-omega-institute/trureturing-experiments/blob/3038d35face6a19c2bab915964e2b1fbcd122c0a/experiments/quantum-geometry/fixed-pinching-lorentz-covariance/README.md#two-calibrated-axes-bound-errors-of-a-fixed-channel

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint.midpoint_stability`
