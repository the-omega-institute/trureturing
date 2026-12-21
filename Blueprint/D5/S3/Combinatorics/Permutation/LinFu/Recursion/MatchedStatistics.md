# Preservation in the positive-right case

## Abstract

The corrected product transports the four permutation statistics through the cut.

**Theorem 1.1 (Preservation in the positive-right case).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics.positive_matches`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics.positive_matches` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursive invariant includes the first permutation entry as well as the four readouts needed at threshold zero. Relabelling, correcting the right factor and grafting carry these relations through a positive-right cut. The unary case follows by adjoining a new root.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics.positive_matches`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeCorrection](../Callan/TreeCorrection.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Recursion/RankedFactors](RankedFactors.md)
