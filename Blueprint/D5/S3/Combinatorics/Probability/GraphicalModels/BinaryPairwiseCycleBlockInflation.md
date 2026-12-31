# Sharp upper gaps and block inflation on all binary pairwise cycle graphs

## Abstract

BinaryPairwiseCycleBlockInflation

**Theorem 1.1 (Actual internal-edge constraints force blockwise support).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longSupport_lift_project`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longSupport_lift_project` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A cycle of length 2q+1+k contracts a consecutive terminal block to the last vertex of the smaller odd cycle. Prescribed zero off-diagonal masses on internal edges force every positive-mass full assignment to be constant along that connected block. The native proof derives pointwise equality from nonnegative table marginals and propagates it along the actual cyclic successor edges; the lift and projection preserve the zero-cell assignment.

**Theorem 1.2 (Inflated model equals the full actual graphical margins).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.blockFits_iff_actual_graph_margins`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.blockFits_iff_actual_graph_margins` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The long cyclic graph is a literal simple graph with successor edges in ZMod of order 2q+1+k. Its compact block-fit presentation is equivalent to specifying the total, every singleton marginal and all four cells on every actual graph edge. Internal edges have equal-bit marginals, whereas crossings have canonical 00, 01, 10 equal masses and zero 11 mass.

**Theorem 1.3 (Every long cycle has exact sharp real and integer maxima).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longCycle_all_residue_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longCycle_all_residue_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary k at least zero, and 1 <= b <= q, the actual cycle of length 2q+1+k has specific integer block margins with real maximum b(q-1)/q and integer maximum b-1. Integer and real tables are transferred by verified finite sum pushforwards; support propagation and crossing lifts prove both directions at the optimization endpoints. This includes both even and odd cycles and does not rely on cut-polytope normality.

**Theorem 1.4 (Every admissible gap fraction is attained on a cycle).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.every_cycle_fraction_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.every_cycle_fraction_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive denominator q and residue 0 <= r < q, and every k at least zero, the actual cycle of length 2q+1+k has concrete pairwise margins with exact real and integer upper maxima whose difference is r/q. This is the sharp attainment half of the cycle spectrum in Sullivant 2006, Section 5, p.444, and the earlier BinaryPairwiseCycleGap module proves termwise denominator restrictions. For arbitrary margins, the Barahona-Mahjoub cut-polytope sufficiency and Sullivant normality bridge are still the independently reviewed written proof in source-theories PR 1956, not claimed as Lean here. This module does not assert arbitrary-margin global upper endpoint, lower cactus or prefix-order formalization.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.blockFits_iff_actual_graph_margins`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.every_cycle_fraction_attained`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longCycle_all_residue_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longSupport_lift_project`
- Dependency: [D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp](BinaryPairwiseOddCycleSharp.md)
