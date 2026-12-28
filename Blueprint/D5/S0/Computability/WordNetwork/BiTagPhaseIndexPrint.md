# Production indexing, restoration and printing

## Abstract

Indexing, restoring and printing on the literal six-state bi-tag table.

**Theorem 1.1 (Consume one zero at each indexed divider).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.index_production_prefix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.index_production_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For scannable used cells and green rows, the counted index pass marks the covered production prefix and leaves the unconsumed right suffix.

**Theorem 1.2 (Restore the even print prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restore_production_prefix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restore_production_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The restoring pass turns the encoded zero rows back to green, rebuilds the left prefix and leaves the right suffix in state one.

**Theorem 1.3 (Count the dividers of a letter rule).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.aRule_dividers`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.aRule_dividers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every letter-rule row has six separators, independent of the length of its green run.

**Theorem 1.4 (Count the dividers of an action rule).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.actionRule_dividers`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.actionRule_dividers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A one-letter or two-letter action rule has seven separators.

**Theorem 1.5 (Count the dividers of intercalated rows).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.nonempty_count`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.nonempty_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a nonempty list of rows, each with n separators, and a gap with k separators. Intercalating the gap between consecutive rows gives a separator count that, after adding k, equals the number of rows times (n + k).

**Theorem 1.6 (Concatenate admissible print edges).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_append`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All symbols in the concatenation are zero bits or separators if both edges satisfy that condition.

**Theorem 1.7 (Extend an admissible print edge).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_cons`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_cons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Prefixing an admissible edge by a zero bit or a separator preserves admissibility.

**Theorem 1.8 (Admit a row of zero bits at the print edge).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_zeros`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_zeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every symbol in a repeated zero run is a zero bit.

**Theorem 1.9 (Print a counted run of zero pairs).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_zero_pairs`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_zero_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The table consumes three green symbols for each pair of zeros added at the right edge, preserving the intervening data.

**Theorem 1.10 (Print a counted run with a separator).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_separated_run`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_separated_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected print branch appends the given number of zero pairs followed by a separator and a zero, and restores the recorded left boundary.

**Theorem 1.11 (Enter the selected print branch).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.begin_selected_print`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.begin_selected_print` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The print entry changes the marked prefix to its reversed print encoding and appends the first two zeros while retaining the existing data.

**Theorem 1.12 (Admit the printed encoding of marks).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_printed_marks`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_printed_marks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every symbol produced by the mark-to-print map is a zero bit or separator.

**Theorem 1.13 (Count separators across concatenation).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count_add`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The separator count on two concatenated tape words is the sum of their individual counts.

**Theorem 1.14 (Count no separators in a green row).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.green_count`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.green_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word made entirely of green symbols has separator count zero.

**Theorem 1.15 (Count one delimiter per green row).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each green row contributes the separator that follows it, in addition to the separators already present in the suffix.

**Theorem 1.16 (Keep the covered prefix scannable).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_scannable`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_scannable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Indexing green rows extends a scannable used prefix with green symbols and blanks only.

**Theorem 1.17 (Expand the indexed production prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_layout`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_layout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The covered part has the leading green marks, the original used cells, a blank before each row and a final blank.

**Theorem 1.18 (Concatenate even runs in print order).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.evenBlocks_join`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.evenBlocks_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encoding a concatenation of runs is the same as encoding its first part over the encoded second part and tail.

**Theorem 1.19 (Concatenate runs in restoration order).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restoredLeft_join`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restoredLeft_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restoring the first group and then the second restores exactly the concatenated list of runs.

**Theorem 1.20 (Identify the printed encoding of indexed green rows).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.indexedMarks`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.indexedMarks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each entry n in rows gives the half-length of a green row of 2n cells. The printed word starts with a separator. In reverse row order, each row contributes one zero per green cell followed by a separator. For s spacers and r rows, the remaining run has 2s + r + 1 zeros. A closing separator and the unchanged tail follow.

**Theorem 1.21 (Restore the literal green rows and their dividers).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restored_dividers`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restored_dividers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with a separator before the left suffix and restore the row half-lengths in reverse order. The result begins with a separator. The rows follow in their original order, each with 2n green cells for its entry n and a trailing separator. The left suffix is unchanged.

**Theorem 1.22 (Read the complete halt after the final divider).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.halt_from_dividers`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.halt_from_dividers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start in state u1. From the head outward, the left tape contains used cells (green or blank), a separator, green rows each followed by a separator, the sentinel b, g, blank and the left suffix. The right tape begins with one b per row plus one more b, then a separator and data consisting only of b and separators. The table halts with result true and leaves only the suffix on the left. On the right it leaves a blank, two b symbols, the printed marks, the data and two final b symbols. To print the marks, prepend a blank to the covered prefix, reverse the list and map blanks to separators and green cells to b.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.aRule_dividers`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.actionRule_dividers`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.begin_selected_print`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_layout`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.covered_scannable`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.dividers_count_add`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.evenBlocks_join`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.green_count`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.halt_from_dividers`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.index_production_prefix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.indexedMarks`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.nonempty_count`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_separated_run`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.print_zero_pairs`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restore_production_prefix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restoredLeft_join`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.restored_dividers`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_append`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_cons`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_printed_marks`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint.soundEdge_zeros`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhasePrimitives](BiTagPhasePrimitives.md)
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](TerminalOnlyObstruction.md)
