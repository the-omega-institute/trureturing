# Universal Zero Windows in an Additive Queue

## Abstract

Over a nontrivial finite additive alphabet, with at most one queue length of steps in the window, the number of initial queues that make all rows vanish throughout the window for every initial row vector is zero or an exact power of the alphabet size.

**Definition 1.1 (Scheduled update).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.step`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The selected row receives the head word. The remaining queue words shift forward and the tail receives the head plus or minus the old row. The updated row and tail recover the old row, and the inverse shift recovers the rest of the queue. The update is an additive equivalence.

**Definition 1.2 (Evolution).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.evolve`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.evolve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The address at time t determines the update from time t to time t+1. Composing the updates gives an additive equivalence from the initial state to the state at any finite time.

**Definition 1.3 (Rows and queue prefix).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.observation`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.observation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The observation at time t consists of the full row vector and the first h words of the queue. It is surjective because the state evolution is invertible and any queue prefix can be extended by zeros.

**Definition 1.4 (Universal zero queue).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.Good`

*Formalization.* `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.Good` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed schedule, a good initial queue makes every row vector vanish at times t through t+h inclusive, for every choice of initial rows.

**Theorem 1.5 (Inclusive zero window).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.zero_window_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.zero_window_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When h does not exceed the queue length, the h head words read from time t onward are precisely the first h queue words at time t. If all rows vanish throughout the window, each of those words must be zero when written. Conversely, if those words and the initial rows of the window are zero, each update preserves the zero row vector. When h is zero only the row vector at time t is tested.

**Theorem 1.6 (First-pass criterion).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.exists_good_before_return_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.exists_good_before_return_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If t+h is at most the queue length, a good initial queue exists exactly when every row has already been selected before time t. With the zero initial queue, every such write places zero in the selected row. If a row has not been selected, a nonzero initial value on that row is still present at time t. This uses a nontrivial additive group.

**Theorem 1.7 (Exact finite count).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.card_good`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.card_good` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A good initial queue exists exactly when the zero initial queue is good. The observation separates additively into an initial-row term and an initial-queue term. Universal success forces the row term to vanish, and the good queues are then the kernel of the remaining surjective homomorphism.

Over a nontrivial finite group with q elements, if the zero queue is good, the first t addresses cover the row type, which is therefore finite. The queue length L is at least the number of rows plus h. The number of good queues is q to the power L minus the number of rows minus h. Otherwise the count is zero. These conclusions apply at arbitrary t with h at most L. The visit coverage test specifically uses the first-pass assumption of the preceding theorem.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.Good`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.card_good`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.evolve`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.exists_good_before_return_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.observation`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.step`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/ScheduledQueue.zero_window_iff`
