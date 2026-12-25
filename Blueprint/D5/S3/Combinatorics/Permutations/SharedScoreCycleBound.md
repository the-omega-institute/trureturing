# Sharp Shared-Score Success Bound

## Abstract

A shared additive shift can realize all but one row per complete nontrivial permutation cycle.

**Definition 1.1 (Least maximizer).**

Lean statement: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.Wins`

*Formalization.* `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.Wins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A winner has maximal score and beats every smaller label strictly.

**Definition 1.2 (Complete cycles).**

Lean statement: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.fullCycles`

*Formalization.* `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.fullCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the nontrivial cycle factors whose supports lie in the specified set of rows.

**Definition 1.3 (Successful rows).**

Lean statement: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.successes`

*Formalization.* `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.successes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a row indexed by a moved point, the unshifted score must select its successor and the shifted score must select the point itself. Each row has an independent initial score vector. The same real increment is added to every row.

**Theorem 1.4 (Simultaneous feasibility).**

Lean statement: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A set of moved points admits simultaneous success exactly when it contains no complete cycle support.

The two winner comparisons force the increment to decrease strictly from each successful point to its successor. The fixed tie break makes one of the two comparisons strict. Conversely, a strict increment difference admits a base score row with both prescribed winners. When every cycle is cut, the first forward exit time from the row set supplies a strictly decreasing increment.

**Theorem 1.5 (Sharp success count).**

Lean statement: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.sharp_success_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.sharp_success_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest number of successful rows is the number of tested moved points minus the number of nontrivial cycles supported entirely on those points.

Every complete cycle must contain an unsuccessful row. Their disjoint supports give distinct omissions. Conversely, omit one representative from each complete cycle and apply simultaneous feasibility to the remaining rows.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.Wins`
- Truth anchor: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.fullCycles`
- Truth anchor: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.sharp_success_bound`
- Truth anchor: `D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.successes`
