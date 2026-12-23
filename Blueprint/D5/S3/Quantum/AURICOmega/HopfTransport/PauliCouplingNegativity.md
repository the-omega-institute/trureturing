# Minimum Bell-weight negativity at fixed Pauli marginals

## Abstract

The largest marginal probability controls the smallest attainable Bell-weight negativity.

**Theorem 1.1 (Sharp minimum over equal-marginal joint laws).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity.minimum_bell_weight_negativity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity.minimum_bell_weight_negativity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a probability vector on the four Pauli labels and let m be its largest weight. For each joint law with both marginals p, let q be its XOR probabilities. The minimum of max(0, max q − 1/2) is max(0, 2m − 3/2), and some joint law attains it. The entry pairing a heaviest label with itself bounds the identity weight below. A star coupling centered at that label gives an attaining law. For the Bell-diagonal output in the prepared-singlet Pauli model, this scalar is the negativity.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity.minimum_bell_weight_negativity`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts](PauliCouplingCuts.md)
