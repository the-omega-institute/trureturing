# Connected intervals in a cycle

## Abstract

Orient the standard cycle on m+3 vertices. A proper connected vertex set is a cyclic interval and its complement is a cyclic interval. A required vertex provides a reference coordinate for the omitted intervals.

**Definition 1.1 (Cyclic arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Starting at a, take the vertices with forward modular offsets less than the specified length.

**Theorem 1.2 (Membership in a cyclic arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.mem_arc`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.mem_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex is in the arc exactly when its forward modular offset from the starting vertex is below the length.

**Theorem 1.3 (Connectivity of an arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arc of positive length induces a connected subgraph. Consecutive offsets form a walk from the initial vertex to every included vertex.

**Theorem 1.4 (A proper connected set is an arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.eq_arc_of_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.eq_arc_of_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A connected induced set omitting a vertex is a cyclic arc. Cutting the cyclic order at the omitted vertex gives an ordinary interval of occupied positions.

**Theorem 1.5 (Size of a cyclic arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_arc`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cardinality is the smaller of the requested length and the order of the cycle.

**Theorem 1.6 (The start of a proper positive arc).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed positive length below the cycle order, different starting vertices give different arcs.

**Definition 1.7 (An inclusive coordinate interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the cycle vertices whose offsets from the anchor are between the two given endpoints, inclusive.

**Definition 1.8 (Connected cycle sets through marks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are vertex sets of the standard cycle that contain the given finite set of marks and induce a connected graph.

**Definition 1.9 (Cyclic gap boundaries).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Record the forward offsets of all marks from the anchor, together with the cycle length so that the final gap ends at a copy of the anchor.

**Definition 1.10 (Allowed deleted intervals).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An admissible pair of inclusive endpoints lies strictly between the repeated anchor positions and avoids every boundary.

**Definition 1.11 (Complementation into the gaps).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For marks containing the anchor, the full cycle corresponds to the empty complement. Every other marked connected induced set corresponds to the unique inclusive deleted interval in a gap.

**Definition 1.12 (Consecutive boundary pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A gap is an increasing pair of boundary offsets with no boundary strictly between them.

**Theorem 1.13 (Connected sets through any nonempty marks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a mark as anchor. The count is one for the full cycle plus the sum of the binomial coefficients choose(r-l, 2) over consecutive boundary pairs (l,r).

**Theorem 1.14 (Connected cycle sets through one vertex).**

$$\operatorname{rooted}\left(\operatorname{cycleGraph}\left(m + 3\right), a\right) = 1 + \operatorname{choose}\left(m + 3, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_cycle_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a cycle of order k=m+3, there is one gap of length k and the rooted count is one plus choose(k,2).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.arc_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_arc`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_cycle_singleton`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.eq_arc_of_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.mem_arc`
