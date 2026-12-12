# Child generation for saturated ladder runs

## Abstract

Anchored splits of a saturated interior run have a uniform finite extension cutoff for every marker.

**Theorem 1.1 (Clipped length on the growing side).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.opposite_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.opposite_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with a run of cap C and extend it by any nonnegative length. Fix an offset d less than C from either end and overwrite that column. The clipped length on the opposite side takes every integer from C − 1 − d through C.

**Theorem 1.2 (Canonical interior scan).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.canonical_of_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.canonical_of_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A decomposition into positive-length chunks with distinct adjacent symbols specifies the maximal runs of the interior. Clip each run to its symbol cap, expand it, and append the original terminal column.

**Theorem 1.3 (Merge across an empty side).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.normalize_merge_across_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.normalize_merge_across_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal-symbol chunks separated by a zero-length chunk normalize exactly as their joined chunk in the full surrounding context. The join may merge into further context before clipping.

**Theorem 1.4 (Normalize an anchored overwrite).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.child_eq_normalize`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.child_eq_normalize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inserting extra columns before the selected run and overwriting the anchored column gives the same canonical word as inserting the three split chunks between the surrounding chunks and normalizing together. Either side may be empty. The terminal column is appended separately.

**Theorem 1.5 (Exact child range under extension truncation).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.anchored_child_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.anchored_child_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either anchor and offset d less than the run cap, extensions from zero through d + 1 give all normalized children for each fixed marker. Every larger inclusive extension bound gives the same range, preserving the marker in each witness. The strict offset bound ensures the split run has positive cap. Other symbols, including those in the surrounding context, may have cap zero. Finite marker choices give a finite total child set. With natural numbers as symbols and markers, constant cap one, empty contexts, offset zero, and terminal zero, extension zero gives the distinct children [n, 0] for markers n.

**Theorem 1.6 (Portable saturated branch).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturatedSuccessor_eq_child`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturatedSuccessor_eq_child` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The portable verifier decodes the column and row by dividing the vertex label by two and taking its remainder. The original run offset j ranges from zero through 30. For j at most 15 the overwrite stays at j. For j greater than 15 it advances by the inserted length, fixing the distance 30 − j from the right. The assigned row takes either forbid or require. The doubly forbidden symbol has cap one and is excluded from this branch.

**Theorem 1.7 (Exact portable child range).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturated_successor_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturated_successor_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With d the distance from the selected end, any inclusive extension bound at least d + 1 yields the exact set of children for the two assignments and all extensions. Here d is at most 15, so the uniform bound 16 suffices. The portable loop uses the inclusive bound 32. This describes child words at a specified split. Transferring the good-split predicate between physical families is a separate graph statement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.anchored_child_range`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.canonical_of_decomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.child_eq_normalize`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.normalize_merge_across_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.opposite_range`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturatedSuccessor_eq_child`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.saturated_successor_range`
