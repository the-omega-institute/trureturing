# Probe displacement of a closed word of normal factors

## Abstract

A single integer commutator witness gives the displacement of every based probe.

**Theorem 1.1 (The guard-square remainder controls all probes).**

Lean statement: `D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement.closed_normal_probe_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement.closed_normal_probe_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordered factors of a closed normal word multiply to an integer quaternion. The closed-word congruence gives one scalar term and one integer remainder.

To compare the cleared transported probe with the norm-scaled probe, commute the probe past the word before multiplying by the conjugate. The scalar term commutes with every probe, so the same remainder supplies the commutator in each comparison.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement.closed_normal_probe_displacement`
- Dependency: [D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence](ClosedNormalWordCongruence.md)
