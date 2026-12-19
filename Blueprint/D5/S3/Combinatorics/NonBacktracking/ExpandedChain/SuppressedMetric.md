# The dart Kemeny metric of the suppressed core

## Abstract

At a branch head the core walk chooses uniformly among outgoing strands other than the reverse. The subdivision between branches gives deterministic steps.

**Theorem 1.1 (The core transition is doubly stochastic).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original branch degree counts outgoing core darts. Excluding the reverse gives the row normalization. Reversal interchanges incoming and outgoing sums.

**Theorem 1.2 (The core transition is irreducible).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projecting original graph dart steps to strand starts connects the weak support. Balance converts this connectivity into directed reachability.

**Theorem 1.3 (Each nonconstant coloring has a crossing core edge).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any branch coloring with two different values, a core edge joins branches with different values. The conclusion uses the chosen representative orientation.

**Theorem 1.4 (The original dart metric from core lengths).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite connected simple graph of minimum degree at least two with a branch, the uniform first-hit Kemeny constant on its darts plus one half equals the core edge-length quadratic divided by twice the original edge count. The identity uses equations (2.3) and (2.4) of Li, Sun and Yang, arXiv:2612.12817v1, for the graph walk and its metric.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore](SuppressedCore.md)
