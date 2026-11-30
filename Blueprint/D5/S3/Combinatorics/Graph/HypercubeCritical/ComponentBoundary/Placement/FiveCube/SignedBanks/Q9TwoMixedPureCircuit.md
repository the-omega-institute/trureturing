# Pure support in the thirteen-pure branch

## Abstract

Distance-four geometry and code shortening force a pure transverse codeword at high occupancy.

**Theorem 1.1 (Rank-one fields give a joint chosen occupancy bound of one hundred).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9RankOneBankCapacity.chosen_capacity_of_rank_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9RankOneBankCapacity.chosen_capacity_of_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a common occupied bank and one-dimensional shortened codes, each colour has one support on the pivot transverse parity and its signed free twist on the other parity. Distance four bounds the two pivot supports by six sites in total.

A singleton twists to five neighbours, and the opposite support twists into the distance-three and distance-five layers of the singleton. If both pivot supports have at least two sites, each has two sites at distance two and its one-flip neighbourhood has size eight. In both cases the twisted supports use at most sixteen sites in total. Six banks per colour on the pivot parity and four on the other give the bound one hundred.

**Theorem 1.2 (Two mixed banks at occupancy 129 force a pure transverse codeword).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TwoMixedPureCircuit.pure_circuit_of_two_mixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TwoMixedPureCircuit.pure_circuit_of_two_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If both pure shortenings vanish, restriction to the two mixed banks is injective for each colour. The two nonzero restrictions are orthogonal under the transverse parity pairing and therefore have dimension one. Both full shortenings then have dimension one. Self-duality bounds each colour support by nine banks.

The two mixed banks share a transverse parity. The opposite parity therefore has at most eight occupied banks counted across both colours. A singleton pivot bounds its colour by five sites per opposite-parity bank, while the other colour has at most eleven. If both pivot supports have two sites, the weighted count is at most 120. Thus one colour has a nonzero transverse codeword supported wholly on its pure banks. This is a constraint on the five-free-axis candidate of Hong, Wu and Xia's Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.3 (Thirteen pure banks at occupancy 129 force a pure transverse circuit).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureCircuit.pure_circuit_of_thirteen_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureCircuit.pure_circuit_of_thirteen_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Thirteen pure banks leave at most three mixed banks. A single mixed bank violates orthogonality. With zero mixed banks, every nonzero column of an occupied colour already lies on its pure support. With two mixed banks, the preceding pure-codeword argument bounds occupancy by 120 under vanishing of both pure shortenings.

Three mixed banks give full transverse coverage and the same transverse parity. The restrictions of the two shortened codes to the mixed banks form a line and its orthogonal plane. If both pure shortenings vanish, the mixed restriction determines every column. A parity-normalized column indexed by a free word outside that colour's union of mixed sites must vanish. The raw banks on the common parity use only the union of mixed sites. The raw banks on the opposite parity use only its one-flip neighbourhood. The line colour has the same support at all mixed banks, giving distance four between the two unions of mixed supports. The neighbourhood bounds then give at most 120 chosen points.

**Theorem 1.4 (The signed free twist localizes changes in compressed columns).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FreeTwistLocality.weighted_row_eq_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FreeTwistLocality.weighted_row_eq_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Agreement of compressed fields outside a set of free words gives the same weighted signed row wherever the row reads only agreeing sites. On the reference transverse parity this requires all one-flip sites to lie outside the exceptional set. On the opposite parity it requires all two-flip sites to lie outside it, including the unchanged site obtained by flipping the same coordinate twice.

The comparison holds after the same scalar readout on both fields. Applying the centred ternary lift therefore preserves the row equality without assuming that the lift respects addition. A quotient perturbation affects a pure-codeword defect only within the indicated neighbourhood.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FreeTwistLocality.weighted_row_eq_outside`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9RankOneBankCapacity.chosen_capacity_of_rank_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureCircuit.pure_circuit_of_thirteen_pure`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TwoMixedPureCircuit.pure_circuit_of_two_mixed`
