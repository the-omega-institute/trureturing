# The displacement distribution of Stirling permutations

## Abstract

A recurrence gives the attainable displacement compositions and their fibre sizes.

A Stirling word of order n has two copies of each label from 1 to n, with only larger labels between the two copies. Cars arrive in word order and take the first vacant spot at or above their preference. The displacement composition lists the occupied spot minus the preference for each arrival.

The frozen result for journal Problem 48 shows that every allowed number of nonzero entries occurs for each positive order. Problem 5 in Section 6 of the arXiv preprint asks for the full set of lists. `D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result`

**Definition 1.1 (Projecting to displacement compositions).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementSupport`

*Formalization.* `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A state records the displacement list and one overflow bit per arrival, set when the occupied spot exceeds the current order. Start at order zero with both lists empty. At each order, apply the insertion update at every cut of each reachable state. The support is the finite set of displacement lists obtained by dropping the overflow bits.

**Definition 1.2 (Counting words above each displacement composition).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementWeight`

*Formalization.* `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty state has weight one. Each cut contributes the full weight of its predecessor state to the successor, even if another cut reaches the same successor. For a list d, sum the resulting weights over all states with displacement list d. An empty sum is zero.

**Theorem 1.3 (The recurrence gives the exact support and fibre sizes).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result` (`✓ std3`). ∎

*Resolves.* `Problems/stirling-displacement-distribution` (proved) by `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"stirling-displacement-distribution","declaration_gid":"D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner (2024). *On the lucky and displacement statistics of Stirling permutations*. DOI: [10.48550/arXiv.2403.03280](https://doi.org/10.48550/arXiv.2403.03280). URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html>.

*Commentary.*

For every natural order n, the support equals the image of displacement on all Stirling words of order n. Its cardinality counts the distinct displacement compositions. For every list d of natural numbers, the projected weight is the number of words with displacement d. This last equality answers the enumeration part of Problem 6. The orbit question is outside the theorem's scope.

Remove the adjacent pair of largest labels to recover a unique smaller word and insertion cut. Parking at or below the old cutoff n is preserved for old cars. The cars above n occupy consecutive spots in arrival order. If r old overflow cars precede the cut, the new cars take spots n + r + 1 and n + r + 2 with preference n + 1, so their displacements are r and r + 1. Each old overflow car after the cut gains two units of displacement. All other old displacements stay the same.

For the overflow bits, insert two ones at the cut and clear the first one of the resulting list because that arrival parks at n + 1. The insertion bijection transfers reachability and multiplicity at each order. Projecting the reached states and summing their weights gives the two equalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementSupport`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.displacementWeight`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result`
- Truth anchor: `D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingLuckyCount](StirlingLuckyCount.md)
