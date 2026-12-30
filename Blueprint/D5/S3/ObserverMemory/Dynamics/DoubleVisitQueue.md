# Correctness prefixes under two visits per period

## Abstract

Two binary FIFO rules with cold queues admit an exact comparison of phase-prefix correctness and exact counts on a common period.

**Theorem 1.1 (All prefixes and the two strictness thresholds).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.prefix_dominance`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.prefix_dominance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each channel reads every row twice during the same positive period. A labeled schedule identifies each phase with a row and its first or second visit. Any ordinary timetable with exactly two readings per row admits this labeling. Each channel starts with arbitrary row errors and a zero queue of length twice the period. An update writes the queue head into the selected row and appends either the old error or its XOR with the head.

A phase reading is correct if the old errors are zero on every channel. At any fixed phase, the rule appending the old error gives at least as many correct readings as the XOR rule on every prefix. It gives strictly more exactly when a selected initially erroneous first-visit row is present and the prefix length is at least ten, or a selected initially erroneous second-visit row is present and the prefix length is at least five.

A word returns from the queue tail to the head after two full schedule periods. In a row's visit sequence this takes four visits. The word then determines the error at the next visit, giving a five-cell recurrence. An initially correct row contributes zero throughout. Each initially erroneous row therefore contributes one of just two phase sequences, according to its visit class. Checking the short prefixes in a common period and adding complete-period counts gives the criterion for every length.

**Theorem 1.2 (Error counts over 105 consecutive phase occurrences).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.period_errors`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.period_errors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the chosen phase, consider any consecutive window of 105 occurrences. If neither visit class contains a selected initially erroneous row, both rules make zero errors. If exactly one class does, the XOR rule makes 50 errors and the old-error rule 21. If both do, the counts are 75 and 42, respectively. Periodicity makes these counts independent of the starting occurrence.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.period_errors`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue.prefix_dominance`
