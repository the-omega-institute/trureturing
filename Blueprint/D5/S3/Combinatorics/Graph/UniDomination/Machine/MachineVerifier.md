# NP verification of the weak graph threshold

## Abstract

NP verification of the weak graph threshold.

**Theorem 1.1 (thresholdLanguage_inNP).**

Lean statement: `D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier.thresholdLanguage_inNP`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier.thresholdLanguage_inNP` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The verifier rejects malformed adjacency words and uses one bit per vertex to select a packing. It checks disjoint closed neighborhoods and compares the squared weight to the cleared squared threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier.thresholdLanguage_inNP`
