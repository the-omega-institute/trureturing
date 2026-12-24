# Rising chains above the bottom

## Abstract

The least available merge labels give the unique rising chain above bottom.

**Theorem 1.1 (The strict labeling above bottom).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.strict_el_above_bottom`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.strict_el_above_bottom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For every n at least two and every pair of faces x at most y with x above bottom, a saturated chain from x to y has a strictly increasing merge-label word. Every strictly increasing saturated chain equals this chain, and its word is strictly lexicographically smaller than the word of each different saturated chain.

Set N to n choose two and r to the rank of the source partition. A bad cut receives r plus the number of bad cuts strictly to its right. A good cut receives N minus the number of good cuts strictly to its right. Both counts use all present cuts, including those that survive to the target. Each cover determines the deleted cut.

A cut is available exactly when it is absent from the target. The unique least label is at the rightmost available bad cut, or at the leftmost available good cut when no available bad cut remains. The locality lemmas imply that successive least labels rise. A rising chain that bypasses the rightmost available bad cut would encounter a nonincrease at the first deletion at or beyond that cut. With only good available cuts a backward deletion also causes a nonincrease. The first differing edge decides the strict lexicographic comparison.

**Theorem 1.2 (Rank adjustment).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.weak_rising_iff_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.weak_rising_iff_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For every n at least two and every saturated chain whose lower endpoint is above bottom, the rank-adjusted labels are weakly increasing exactly when the original labels are strictly increasing. The adjustment subtracts the source rank. Each label is at least its subtracted rank and each cover raises rank by one. The same positionwise subtraction preserves strict lexicographic comparison between chains in an interval.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.strict_el_above_bottom`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.weak_rising_iff_strict`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality](RossiCutLocality.md)
