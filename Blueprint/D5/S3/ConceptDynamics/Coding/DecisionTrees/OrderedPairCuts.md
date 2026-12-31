# Finding two positions by prefix counts

## Abstract

Fixed prefix queries must include every internal cut, and deterministic adaptive prefix queries have an exact capacity for identifying a pair of ordered positions.

**Theorem 1.1 (Fixed cuts).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two positions are selected from a linearly ordered set, with repetition allowed. A cut reports the number of selected positions strictly below it. A fixed set of cuts determines the unordered pair precisely when it includes every internal cut.

If one internal cut is omitted, the repeated pair immediately to its left and the repeated pair immediately to its right agree on all the retained cuts. The internal counts, together with the known zero and full counts at the endpoints, locate the smaller position at the first increase and the larger position where the count reaches two.

**Theorem 1.2 (Exact adaptive capacity).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.adaptive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.adaptive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A deterministic adaptive protocol identifies every unordered pair within d queries on each actual path exactly when the positive number of positions is at most the capacity for d. The capacity is one at zero. At budget 2k+1 it is 2 raised to k+1, and at budget 2k+2 it is three times 2 raised to k.

A count of zero or two leaves both positions in one interval. A count of one leaves one position in each of two separated intervals. Every further cut can split at most one of those intervals. The exact cost of the split state is the sum of the two ceiling base-two logarithms, even when a protocol interleaves the searches.

The two same-interval branches and the split-state cost constrain both sides of the first cut. Comparing these constraints by budget parity gives the capacity. An internal split of the stated sizes realizes it, and each branch recursively builds a protocol. Cuts with a fixed answer, repeated questions, and early stopping are covered by the actual-transcript formulation.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.adaptive_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.fixed_iff`
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../Experiment/PassiveAdaptiveTranscriptUpperBound.md)
