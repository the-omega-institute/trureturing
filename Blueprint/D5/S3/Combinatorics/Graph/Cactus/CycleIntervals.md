# Connected intervals in a cycle

## Abstract

Orient the standard cycle on m+3 vertices. A proper connected vertex set is a cyclic interval and its complement is a cyclic interval. A required vertex provides a reference coordinate for the omitted intervals.

The frozen standard-cycle arc API supplies the connected proper intervals, their cardinalities and the uniqueness of their starting vertex.

**Definition 1.1 (A discrete open-left interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an anchor a on the cycle of order m+3 and natural numbers l and r, include exactly the vertices x with l < (x−a).val ≤ r, using the forward modular offset. The discrete interval (l,r] is open on the left and closed on the right.

**Definition 1.2 (Connected cycle sets through marks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are vertex sets of the standard cycle that contain the given finite set of marks and induce a connected graph.

**Definition 1.3 (Cyclic gap boundaries).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Record the forward offsets of all marks from the anchor, together with the cycle length so that the final gap ends at a copy of the anchor.

**Definition 1.4 (Allowed deleted intervals).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural order k and finite boundary set B, take the pairs (l,r) of natural offsets with l < r < k and no b in B satisfying l < b ≤ r. A left endpoint may be 0 or another boundary.

**Definition 1.5 (Complementation into the gaps).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the standard cycle of order k=m+3, let the finite mark set M contain the anchor a and take the boundaries to be the marked offsets together with k. The forward map sends none to the full cycle and an admissible pair (l,r) in deletedIntervals k B to the complement of the interval with offsets l < (x−a).val ≤ r, where B is the boundary set. The inverse sends the full cycle to none and every proper marked connected set to the unique pair for its complement. The left endpoint may be a boundary.

**Definition 1.6 (Consecutive boundary pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A gap is an increasing pair of boundary offsets with no boundary strictly between them.

**Theorem 1.7 (Connected sets through any nonempty marks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For the standard cycle of order k=m+3, let M be a finite mark set and a ∈ M. This is §2.4, Lemma 8: the count is one for the full cycle plus the sum of choose(r−l,2) over consecutive boundary pairs (l,r) of boundaries a M. The paper’s gap has g=r−l−1 unmarked vertices, with T(g)=choose(r−l,2). The repository proof uses its explicit complementation equivalence and finite interval count.

**Theorem 1.8 (Connected cycle sets through one vertex).**

$$\operatorname{rooted}\left(\operatorname{cycleGraph}\left(m + 3\right), a\right) = 1 + \operatorname{choose}\left(m + 3, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_cycle_singleton` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For any vertex a of the standard cycle of order k=m+3, the singleton mark gives one gap of k−1 unmarked vertices. Its count is one plus choose(k,2), the singleton case of §2.4, Lemma 8. The repository proof specializes the explicit marked-cycle count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.MarkedCycleSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.boundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_cycle_singleton`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.card_marked_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.complementIntervalsEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.deletedIntervals`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.gaps`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.interval`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/CycleConnectedForcing](../ZeroForcing/CycleConnectedForcing.md)
