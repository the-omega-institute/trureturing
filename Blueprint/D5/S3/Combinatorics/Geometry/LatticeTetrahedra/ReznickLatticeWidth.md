# Clean lattice tetrahedron counterexamples to minimum-width layer occupancy

## Abstract

ReznickLatticeWidth

Reznick, Clean Lattice Tetrahedra, arXiv:math/0606227, Conjecture 17, asserts a width bound and occupancy of every intermediate layer in minimizing directions. We verify the actual exact barycentric and width arithmetic for two clean tetrahedra, including the stronger example that every minimizing direction has an empty layer. The general width bound, Minkowski and Pikhurko arguments, and exhaustive small-k replay remain in the written proof, not claimed native here.

**Definition 1.1 (Strict integer barycentric inequalities).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Inside`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Inside` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Strict integer barycentric inequalities.

**Definition 1.2 (Closed integer barycentric inequalities).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Closed`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Closed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Closed integer barycentric inequalities.

**Definition 1.3 (Positive exact barycentric numerators).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.PositiveBary`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.PositiveBary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive exact barycentric numerators.

**Definition 1.4 (Nonnegative exact barycentric numerators).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.ClosedBary`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.ClosedBary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Nonnegative exact barycentric numerators.

**Theorem 1.5 (Strict coordinates are equivalent to exact positive barycentric weights).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside_iff_positiveBary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside_iff_positiveBary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict coordinates are equivalent to exact positive barycentric weights.

**Theorem 1.6 (Closed coordinates are equivalent to exact nonnegative barycentric weights).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.closed_iff_closedBary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.closed_iff_closedBary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Closed coordinates are equivalent to exact nonnegative barycentric weights.

**Definition 1.7 (Width in a signed integer direction).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.dirWidth`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.dirWidth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Width in a signed integer direction.

**Definition 1.8 (Nonzero signed integer direction).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.NonzeroDir`

*Formalization.* `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.NonzeroDir` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Nonzero signed integer direction.

**Theorem 1.9 (Small width bounds all vertex values in both signs).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.direction_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.direction_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Small width bounds all vertex values in both signs.

**Theorem 1.10 (Complete interior points of T(3,5,17)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside17`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete interior points of T(3,5,17).

**Theorem 1.11 (Complete interior points of T(3,10,43)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside43`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete interior points of T(3,10,43).

**Theorem 1.12 (T(3,5,17) has exactly its four vertices on the lattice boundary).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean17`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

T(3,5,17) has exactly its four vertices on the lattice boundary.

**Theorem 1.13 (T(3,10,43) has exactly its four vertices on the lattice boundary).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean43`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

T(3,10,43) has exactly its four vertices on the lattice boundary.

**Theorem 1.14 (Every nonzero signed direction has width at least three for T(3,5,17)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_ge3`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_ge3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero signed direction has width at least three for T(3,5,17).

**Theorem 1.15 (Only the two signed x-directions can have width at most three for T(3,10,43)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_le3_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_le3_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the two signed x-directions can have width at most three for T(3,10,43).

**Theorem 1.16 (Every nonzero signed direction has width at least three for T(3,10,43)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_ge3`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_ge3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero signed direction has width at least three for T(3,10,43).

**Theorem 1.17 (A signed width-three witness for T(3,5,17)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed width-three witness for T(3,5,17).

**Theorem 1.18 (The x-direction attains width three for T(3,10,43)).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The x-direction attains width three for T(3,10,43).

**Theorem 1.19 (A strictly intermediate integer layer misses all interior lattice points).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane17`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A strictly intermediate integer layer misses all interior lattice points.

**Theorem 1.20 (All interior lattice points of T(3,10,43) lie on x=1).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane43`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All interior lattice points of T(3,10,43) lie on x=1.

**Theorem 1.21 (Every minimizing signed direction has an empty strictly intermediate layer).**

Lean statement: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.every_minimizer_gap43`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.every_minimizer_gap43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every minimizing signed direction has an empty strictly intermediate layer.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Closed`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.ClosedBary`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.Inside`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.NonzeroDir`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.PositiveBary`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean17`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.clean43`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.closed_iff_closedBary`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.dirWidth`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.direction_bounds`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.every_minimizer_gap43`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside17`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside43`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.inside_iff_positiveBary`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane17`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.missing_plane43`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_attained`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width17_ge3`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_attained`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_ge3`
- Truth anchor: `D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth.width43_le3_unique`
