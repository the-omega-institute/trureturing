# Hidden-queue fibers for arbitrary finite schedules

## Abstract

With a fixed visit list and the same initial rows and frames, classify which initial queues and truth tables give the same complete final state. Binary recovery is governed by the two visit parities and, for sparse initial queues, the number of nonzero visits.

**Theorem 1.1 (Exact final-state compatibility).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.schedule_compatible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.schedule_compatible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the initial rows, frames and visit list. Both initial queues must contain at least as many words as the list has visits. The full final states agree exactly when the untouched suffixes agree, the second incoming word at each visit equals the first plus the first truth value minus the second truth value there, and the truth tables have equal even-position sums and equal odd-position sums along the list. Visits can repeat or omit addresses. An empty schedule compares only the initial queues.

Each emitted word is the value written at that visit minus the old row value. The final queue contains the untouched suffix followed by the emitted words in chronological order. Starting with the common initial rows, these words recover every write, including writes subsequently overwritten. Once the writes agree, the old row values cancel when comparing the two frame sums.

**Theorem 1.2 (Sparse binary initial queues).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.sparse_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.sparse_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the two-element field. Fix the initial queue length L at least as large as the number of visits, the initial rows and frames, and a limit of b ones in the entire initial queue. The chosen rows are recoverable from the full final state for every admissible initial queue precisely when each truth-table difference that changes a chosen row and has zero visit parity sums has more than twice b nonzero visits, counting each occurrence.

For a collision, the difference along the schedule is the coordinatewise sum of the two incoming prefixes. Conversely, a difference with zero visit parity sums and at most twice b nonzero visits can split its support into two prefixes with at most b ones each. Give them a common zero suffix to obtain an admissible collision.

**Theorem 1.3 (The row span for unrestricted binary queues).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.recoverable_row_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.recoverable_row_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite set of row labels and unrestricted binary initial queues with at least one word per scheduled visit, a single row is fixed throughout the full final-state fiber exactly when its coordinate unit vector belongs to the span of the two parity visit vectors. Each vector records, at every row, the parity of its number of occurrences in one class of visit positions.

Once the incoming words are allowed to compensate, the compatible truth tables are described by the two parity readouts. A coordinate is fixed when evaluation there annihilates the common kernel. The finite-dimensional span of the readouts is the dual annihilator of that kernel.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.recoverable_row_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.schedule_compatible_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule.sparse_recovery_iff`
- Dependency: [D5/S3/ObserverMemory/Dynamics/HiddenQueue](HiddenQueue.md)
