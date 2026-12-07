# Testing the Contracted Templates

## Abstract

Boundary joins characterize accepted templates independently of the long lengths.

**Theorem 1.1 (The boundary test).**

Lean statement: `D5/S1/Words/DoubleOccurrence/TemplateCriterion.accepts_iff_join_counts`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/TemplateCriterion.accepts_iff_join_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k slots, acceptance requires zero joined boundaries at first. Some first occurrence represents a pair whose deletion produces k minus 4 joined boundaries, leaving exactly one maximal pair.

**Theorem 1.2 (Invariance under changing long lengths).**

Lean statement: `D5/S1/Words/DoubleOccurrence/TemplateCriterion.normalizeLengths_accepts`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/TemplateCriterion.normalizeLengths_accepts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary test uses the distinction between singleton and long blocks and the orientation of each long pair. Changing long lengths to two preserves acceptance.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/TemplateCriterion.accepts_iff_join_counts`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/TemplateCriterion.normalizeLengths_accepts`
- Dependency: [D5/S1/Words/DoubleOccurrence/TemplateDeletion](TemplateDeletion.md)
