# Independent conflict graph coloring, exact geometric obstruction, and weighted fibre stability

## Abstract

Exact fixed-block completion on Hamming-geodesic observed support

**Theorem 1.1 (Geodesic observed support promotes local coordinate agreement to fibre constancy).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_of_geodesic`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_of_geodesic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two observed tuples carrying equal block codes, geodesic descent changes one differing coordinate toward the target without leaving the observed set. Local agreement preserves the label; induction on the number of differing coordinates proves global fibre constancy.

**Theorem 1.2 (Binary labels and binary block codes detect every failed geodesic descent).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_of_universal_binary_local`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_of_universal_binary_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a failed descending pair, encode the two distinguished coordinate values together and all others separately as the other bit. Label the starting point true and every other point false. No observed same-code edge can leave the starting point, while the target has equal code and opposite label. Universal local-to-global sufficiency therefore forces geodesic descent.

**Theorem 1.3 (Exact geometric characterization of universally sufficient local block constraints).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_universal_binary_local`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_universal_binary_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On finite axis sets the one-step descent condition is equivalent to universal sufficiency of local constraints, already for Boolean output and Boolean summaries. The forward proof works with arbitrary output and code types. This is a support-level characterization, not merely a sufficient criterion.

**Theorem 1.4 (Observed fibre constancy is equivalent to an outer table).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_iff_outer`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_iff_outer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a representative of every code with a nonempty observed fibre and give its outer table the representative label. Other codes receive an arbitrary output. Fibre constancy proves agreement with every observed tuple. This claim needs no geodesic assumption.

**Theorem 1.5 (Local admissibility is exactly proper coloring of each axis conflict graph).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.local_iff_proper`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.local_iff_proper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An axis conflict exists when two values give different labels in one common observed context. Such values cannot share a code. Conversely any violation of local agreement yields exactly an axis conflict.

**Theorem 1.6 (Independent proper conflict-graph colorings exactly characterize total fixed-block completion).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.compatible_iff_independent_colorings`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.compatible_iff_independent_colorings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a geodesic observed support, proper colors in the prescribed independent finite capacities are equivalent to a compatible total function in the imported FixedBlockSliceCapacity.Realizable model. Combining local-to-global constancy and outer-table construction gives a witness completion. This does not claim tractable graph coloring for arbitrary supports.

**Theorem 1.7 (The actual Cartesian-hole support satisfies geodesic descent).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.box_complement_geodesic`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.box_complement_geodesic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The target has an outside coordinate. If its value differs, changing that coordinate preserves observation. Otherwise this outside coordinate is already installed and changing any other differing coordinate preserves it. This embeds the imported Cartesian missing-box realization into the larger support geometry.

**Theorem 1.8 (Exact candidate label under fixed admissible colors).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fixed_color_label_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fixed_color_label_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A prescribed label has an outer completion with these colors exactly when every observed point sharing the query code already has the prescribed label. When none does, the query code can receive any label. The proof modifies only that outer-table entry.

**Theorem 1.9 (Every differing coordinate is paid once in the real-output fibre stability bound).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If same-code observed one-coordinate changes have absolute label difference bounded by a coordinate tolerance, then the difference of any same-code observed pair is at most the sum of tolerances over its differing coordinates. Geodesic descent and triangle inequality pay each changed coordinate exactly once.

**Theorem 1.10 (Nonnegative local tolerances uniformly bound observed fibre diameter).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound_full`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum over changed coordinates is bounded by the sum over all axes when every tolerance is nonnegative. This is a deterministic real-output approximation bound, not a stochastic noise assertion.

**Theorem 1.11 (Geodesic descent is exactly connectedness in every Cartesian restriction).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_boxes_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_boxes_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeated target-coordinate descent constructs a rook path that stays within any Cartesian restriction containing its endpoints. Conversely every code fibre is a Cartesian box, so connectedness on all boxes yields universal local-to-global constancy and hence the binary obstruction theorem forces descent. Empty and singleton restrictions are harmless.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.box_complement_geodesic`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.compatible_iff_independent_colorings`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_iff_outer`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fibre_of_geodesic`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.fixed_color_label_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_boxes_connected`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_iff_universal_binary_local`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.geodesic_of_universal_binary_local`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.local_iff_proper`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockIsometricCompletion.weighted_fibre_bound_full`
- Dependency: [D5/S3/Observer/Separation/FixedBlockBoxCompletion](FixedBlockBoxCompletion.md)
