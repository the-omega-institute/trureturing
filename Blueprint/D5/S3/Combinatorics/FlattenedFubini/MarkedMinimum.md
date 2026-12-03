# Competition rankings with a prescribed number of ones

## Abstract

Competition rankings with a prescribed number of ones

Question (8) of Barrese, Elder, Harris and Simpson asks for rankings with exactly j ones. A zero-based competition rank is the number of entries with lower rank. Ordered packing maps occupied ranks to consecutive labels and preserves equality and strict order, including the minimum and every run cut.

The two weak-leader length totals also follow by summing Theorems 3.6 and 5.1 of the original paper over contents beginning with j. The strict-run, strict-leader length count is covered by Run polynomials of strictly flattened Fubini rankings at commit 3ea72b8faa21200ed178b328ed83138dc21c9416. The common marked formula also covers weak runs with strictly increasing leaders.

**Theorem 1.1 (Exactly j ones and r runs).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_eq_available_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_eq_available_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n and j, either run comparison and either leader comparison, the cardinality of length-n competition rankings with j ones and exactly r runs equals the finite double sum. Sum over k from zero to n minus j and l from zero to k. The summand is the length-n, mark-j, run-r transfer on l+1 available labels multiplied by the binomial coefficient k choose l and the sign of k minus l. A path places one letter for every leader and one for every tail occurrence. Every occurrence of the minimum contributes one mark. Positive j retains that label while inclusion–exclusion forces the other k labels to occur.

**Theorem 1.2 (Exactly j ones across all runs).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_all_runs_eq_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_all_runs_eq_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n and j under each of the four conventions, summing the fixed-run count over r from one to n counts all length-n competition rankings with j ones. The run count uniquely determines the summand of each ranking. Both finite sums retain the positive minimum mark. For j greater than n the counted family is empty. The written solution also derives scalar specializations of the series.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_all_runs_eq_transfer`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum.rankingCount_eq_available_transfer`
- Dependency: [D5/S3/Combinatorics/FlattenedFubini/RunTransfer](RunTransfer.md)
