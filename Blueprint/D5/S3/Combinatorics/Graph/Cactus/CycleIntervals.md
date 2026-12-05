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

Let S be a finite set of vertices of the standard cycle on m+3 vertices. If S omits some vertex and its induced graph is connected, then there exist a start u and a length i with 1 ≤ i and S = arc u i. Cutting the cyclic order at the omitted vertex gives an ordinary interval of occupied positions.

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

**Definition 1.7 (A discrete open-left interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an anchor a on the cycle of order m+3 and natural numbers l and r, include exactly the vertices x with l < (x−a).val ≤ r, using the forward modular offset. The discrete interval (l,r] is open on the left and closed on the right.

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

For a natural order k and finite boundary set B, take the pairs (l,r) of natural offsets with l < r < k and no b in B satisfying l < b ≤ r. A left endpoint may be 0 or another boundary.

**Definition 1.11 (Complementation into the gaps).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the standard cycle of order k=m+3, let the finite mark set M contain the anchor a and take the boundaries to be the marked offsets together with k. The forward map sends none to the full cycle and an admissible pair (l,r) in deletedIntervals k B to the complement of the interval with offsets l < (x−a).val ≤ r, where B is the boundary set. The inverse sends the full cycle to none and every proper marked connected set to the unique pair for its complement. The left endpoint may be a boundary.

**Definition 1.12 (Consecutive boundary pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A gap is an increasing pair of boundary offsets with no boundary strictly between them.

**Theorem 1.13 (Connected sets through any nonempty marks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For the standard cycle of order k=m+3, let M be a finite mark set and a ∈ M. This is §2.4, Lemma 8: the count is one for the full cycle plus the sum of choose(r−l,2) over consecutive boundary pairs (l,r) of boundaries a M. The paper’s gap has g=r−l−1 unmarked vertices, with T(g)=choose(r−l,2). The repository proof uses its explicit complementation equivalence and finite interval count.

**Theorem 1.14 (Connected cycle sets through one vertex).**

$$\operatorname{rooted}\left(\operatorname{cycleGraph}\left(m + 3\right), a\right) = 1 + \operatorname{choose}\left(m + 3, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_cycle_singleton` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For any vertex a of the standard cycle of order k=m+3, the singleton mark gives one gap of k−1 unmarked vertices. Its count is one plus choose(k,2), the singleton case of §2.4, Lemma 8. The repository proof specializes the explicit marked-cycle count.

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
