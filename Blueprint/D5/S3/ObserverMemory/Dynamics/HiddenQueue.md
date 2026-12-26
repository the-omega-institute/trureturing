# Target Fibers of a Hidden Additive Queue

## Abstract

In a complete traversal that visits each row once before the queue returns, the two parity sums characterize target compatibility with the full final state. Each compatible target determines its initial queue.

**Definition 1.1 (State).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.State`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.State` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The state records the current rows, the two frame values, and the ordered queue.

**Definition 1.2 (Update at one address).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.step`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the target from the rows to express the update as the existing scheduled queue equivalence. The selected row becomes the target plus the incoming word. The outgoing word is the incoming word plus the target-minus-old-row error. Swap the frames and add the error to the second frame. An empty queue leaves the state unchanged and is never read during the complete traversals in the theorems.

**Definition 1.3 (Scheduled execution).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.run`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.run` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The address list is fixed and its updates are executed in order.

**Definition 1.4 (Frame recurrence).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.frameRun`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.frameRun` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each ordered error swaps the two current frame values and then adds to the second.

**Definition 1.5 (Even and odd sums).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.paritySums`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.paritySums` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Number the first visited row zero. The first sum is taken over the even positions, and the second over the odd positions.

**Definition 1.6 (Final state of one traversal).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.finalState`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.finalState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The traversal is given by a bijection from the ordered positions to rows. The initial queue consists of one incoming word for each row in visit order, followed by an arbitrary suffix. Thus no appended word returns during the traversal.

**Theorem 1.7 (Exact compatibility).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.compatible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueue.compatible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each visit the old row is still its initial value. The appended word is the final value of that row minus its initial value. The final queue therefore begins with the original suffix and ends with those differences in visit order.

To match a given final state, the candidate incoming word is the observed final row minus the candidate target row. The suffix is fixed. The remaining condition is equality of the even and odd sums of target values. The equal initial frames and rows cancel from the frame comparison, including an odd number of visits.

**Definition 1.8 (Fitting target tables).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.Fits`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/HiddenQueue.Fits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A target fits when some initial queue prefix and suffix give the same complete final state from the fixed initial rows and frames.

**Theorem 1.9 (Target fiber cardinality).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.card_fits`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueue.card_fits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least two rows, the first position of each parity is fixed by the parity sum and the remaining values, which are free. With zero or one row only one target fits.

For a finite alphabet, the count is the alphabet size raised to the number of rows minus two, with the subtraction truncated at zero. The Lean statement uses Nat.card and also covers an infinite alphabet under its convention.

**Theorem 1.10 (Single-row range).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.fits_value_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/HiddenQueue.fits_value_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the parity class of the queried position contains another position, every requested value is possible. The change can be offset at the other position in that parity class. A singleton parity class fixes the queried value.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.Fits`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.State`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.card_fits`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.compatible_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.finalState`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.fits_value_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.frameRun`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.paritySums`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.run`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/HiddenQueue.step`
- Dependency: [D5/S3/ObserverMemory/Dynamics/ScheduledQueue](ScheduledQueue.md)
