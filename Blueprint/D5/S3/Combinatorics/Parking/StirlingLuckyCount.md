# Counting Stirling permutations by number of lucky cars

## Abstract

An exact recurrence for the number of Stirling permutations with a prescribed lucky count.

**Definition 1.1 (Stirling permutations with a prescribed lucky count).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.luckyCount`

*Formalization.* `D5/S3/Combinatorics/Parking/StirlingLuckyCount.luckyCount` (`✓ std3`).

*Citation.* Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner (2024). *On the lucky and displacement statistics of Stirling permutations*. DOI: [10.48550/arXiv.2403.03280](https://doi.org/10.48550/arXiv.2403.03280). URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html>.

*Commentary.*

A car is lucky when it occupies its preferred spot. For order n and count k, count the words whose displacement composition has k zero entries. Problem 49 asks for the intermediate counts between one and n.

**Definition 1.2 (The recurrence on overflow vectors).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.distribution`

*Formalization.* `D5/S3/Combinatorics/Parking/StirlingLuckyCount.distribution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner (2024). *On the lucky and displacement statistics of Stirling permutations*. DOI: [10.48550/arXiv.2403.03280](https://doi.org/10.48550/arXiv.2403.03280). URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html>.

*Commentary.*

Record whether each arrival parked above the largest label, along with the number of lucky cars. The empty word has an empty vector and zero lucky cars. For each cut, insert two ones into the vector and replace its first one by zero. Increase the lucky count exactly when that first one belongs to the inserted pair. Add the old state's multiplicity to the resulting state at the next order.

**Definition 1.3 (Summing over the overflow vectors).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.recurrenceCount`

*Formalization.* `D5/S3/Combinatorics/Parking/StirlingLuckyCount.recurrenceCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For count k at order n, sum the state multiplicities with that count over every binary vector of length 2n.

**Theorem 1.4 (The recurrence gives the exact count).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingLuckyCount.result` (`✓ std3`). ∎

*Resolves.* `Problems/stirling-lucky-car-count` (proved) by `D5/S3/Combinatorics/Parking/StirlingLuckyCount.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"stirling-lucky-car-count","declaration_gid":"D5/S3/Combinatorics/Parking/StirlingLuckyCount.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner (2024). *On the lucky and displacement statistics of Stirling permutations*. DOI: [10.48550/arXiv.2403.03280](https://doi.org/10.48550/arXiv.2403.03280). URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html>.

*Commentary.*

Summing the recurrence at order n over all vectors with lucky count k gives the number of order-n Stirling permutations with k lucky cars. Counts greater than the word length are zero.

The two copies of the largest letter are adjacent. Removing them recovers a unique smaller word and insertion cut. Inserting the pair leaves all old parking decisions at or below the old largest label unchanged. The inserted cars and old overflow cars occupy the upper spots in arrival order. The first such arrival takes the new largest label, which explains both the vector update and the change in luck. The insertion bijection therefore transfers the state counts exactly.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.distribution`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.luckyCount`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.recurrenceCount`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingLuckyCount.result`
- Dependency: [D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum](../StirlingLuckyDisplacementSpectrum.md)
