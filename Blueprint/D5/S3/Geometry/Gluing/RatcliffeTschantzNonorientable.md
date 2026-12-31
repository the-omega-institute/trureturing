# The six-octahedron nonorientable cusp-transitive gluing

## Abstract

RatcliffeTschantzNonorientable

Ratcliffe and Tschantz, arXiv:1912.04192, Section 7 Question 2, ask for nonorientable examples satisfying one of their transitivity theorems. This module certifies the actual six-octahedron combinatorial gluing: forty-eight face darts, one hundred forty-four directed edge states, eighteen edge classes, three connected oriented square cusp links, physical face parity and an odd dual triangle, and every permutation of the cusp axes. The complementary hyperbolic realization, face isometries, horospherical completeness and identification of the links as flat tori remain in the written geometric proof, not asserted as native Lean geometry.

**Definition 1.1 (Six regular ideal octahedron copies indexed by S3).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Cell`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Six regular ideal octahedron copies indexed by S3.

**Definition 1.2 (Three physical coordinate axes).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Axis`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Axis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three physical coordinate axes.

**Definition 1.3 (Eight physical face sign triples).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Signs`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Signs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Eight physical face sign triples.

**Definition 1.4 (Literal octahedron face dart).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Dart`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Dart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal octahedron face dart.

**Definition 1.5 (Directed edge state with missing physical axis).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.EdgeState`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.EdgeState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Directed edge state with missing physical axis.

**Definition 1.6 (Ideal-vertex square link face).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Square`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Square` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Ideal-vertex square link face.

**Definition 1.7 (Literal six permutations of physical axes).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axisPerm`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axisPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal six permutations of physical axes.

**Definition 1.8 (S3 composition table).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mul`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

S3 composition table.

**Definition 1.9 (S3 inverse table).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.inv`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.inv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

S3 inverse table.

**Definition 1.10 (Physical sign coordinate).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.bit`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.bit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical sign coordinate.

**Definition 1.11 (Encode physical sign triple).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mkSign`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mkSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Encode physical sign triple.

**Definition 1.12 (Permute face sign coordinates).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.act`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.act` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Permute face sign coordinates.

**Definition 1.13 (Left action on the gluing darts).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.left`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.left` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Left action on the gluing darts.

**Definition 1.14 (Literal paired orbit types).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mateOrbit`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mateOrbit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal paired orbit types.

**Definition 1.15 (Right group shift of each face pairing).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.shift`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.shift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Right group shift of each face pairing.

**Definition 1.16 (Actual paired face dart).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mate`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual paired face dart.

**Definition 1.17 (Physical sign parity determining face orientation).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.parity`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.parity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical sign parity determining face orientation.

**Definition 1.18 (Change departure face across the shared edge).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.flip`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.flip` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Change departure face across the shared edge.

**Definition 1.19 (Forget missing-axis sign in the edge occurrence).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.clear`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.clear` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Forget missing-axis sign in the edge occurrence.

**Definition 1.20 (Actual edge traversal across a face then around an edge).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeNext`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeNext` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual edge traversal across a face then around an edge.

**Definition 1.21 (Undirected local edge occurrence).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOccurrence`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOccurrence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Undirected local edge occurrence.

**Definition 1.22 (Four consecutive directed edge sectors).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOrbit`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOrbit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four consecutive directed edge sectors.

**Definition 1.23 (Actual square link at a physical ideal vertex).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.square`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.square` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual square link at a physical ideal vertex.

**Definition 1.24 (Square faces reached across the four incident faces).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkNeighbors`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkNeighbors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Square faces reached across the four incident faces.

**Definition 1.25 (Iterated side-pairing reachability computation).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Iterated side-pairing reachability computation.

**Definition 1.26 (Explicit orientation sign assignment for each square).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareSign`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Explicit orientation sign assignment for each square.

**Definition 1.27 (Actual orientation transition imposed by paired link sides).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareTransition`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareTransition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual orientation transition imposed by paired link sides.

**Definition 1.28 (Reverse the edge traversal departure side).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.reverseEdge`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.reverseEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reverse the edge traversal departure side.

**Definition 1.29 (Injective coordinate key for a local edge occurrence).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeKey`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeKey` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Injective coordinate key for a local edge occurrence.

**Definition 1.30 (Minimum actual occurrence key in its edge cycle).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeClass`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Minimum actual occurrence key in its edge cycle.

**Definition 1.31 (Enumerate the forty-eight directed states of one missing axis).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeStates`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeStates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Enumerate the forty-eight directed states of one missing axis.

**Theorem 1.32 (Reversing direction preserves the actual edge orbit).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_reverse_same_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_reverse_same_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reversing direction preserves the actual edge orbit.

**Theorem 1.33 (Edge class invariant under traversal and reversal and attained).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_class_consistency`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_class_consistency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Edge class invariant under traversal and reversal and attained.

**Theorem 1.34 (Exactly six global edge classes for each missing axis).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.six_edges_per_axis`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.six_edges_per_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly six global edge classes for each missing axis.

**Definition 1.35 (Link vertex labels from the corresponding actual edge classes).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkVertexClasses`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkVertexClasses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Link vertex labels from the corresponding actual edge classes.

**Theorem 1.36 (Each link has twelve squares, twenty-four sides and twelve vertices).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_cell_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_cell_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each link has twelve squares, twenty-four sides and twelve vertices.

**Definition 1.37 (Physical square corner determined by its two endpoint axes).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkCorner`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkCorner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical square corner determined by its two endpoint axes.

**Theorem 1.38 (Each actual link corner orbit consists of four distinct sectors).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_corner_links`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_corner_links` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each actual link corner orbit consists of four distinct sectors.

**Theorem 1.39 (Every permutation of the three cusp axes occurs).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.all_cusp_permutations`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.all_cusp_permutations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every permutation of the three cusp axes occurs.

**Theorem 1.40 (Composition and inverse act faithfully on physical axes).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axis_action`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axis_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition and inverse act faithfully on physical axes.

**Theorem 1.41 (Fixed-point-free involution preserving physical face parity).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.face_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.face_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fixed-point-free involution preserving physical face parity.

**Theorem 1.42 (Every directed edge returns after four distinct sectors).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_sector_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_sector_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every directed edge returns after four distinct sectors.

**Theorem 1.43 (Every square appears in the computed five-step closure).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_connectivity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_connectivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every square appears in the computed five-step closure.

**Definition 1.44 (Actual side-pairing adjacency relation of link squares).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.LinkStep`

*Formalization.* `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.LinkStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual side-pairing adjacency relation of link squares.

**Theorem 1.45 (Every computed closure entry is related by actual side-pairing paths).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every computed closure entry is related by actual side-pairing paths.

**Theorem 1.46 (Every link square is reachable by actual side-pairing paths).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.every_square_reachable`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.every_square_reachable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every link square is reachable by actual side-pairing paths.

**Theorem 1.47 (Exactly four paired sides on each link square).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_link_sides`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_link_sides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly four paired sides on each link square.

**Theorem 1.48 (Explicit square orientations agree on each paired side).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.oriented_square_links`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.oriented_square_links` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit square orientations agree on each paired side.

**Theorem 1.49 (All left S3 transformations commute with literal face pairing).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.equivariant_faces`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.equivariant_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All left S3 transformations commute with literal face pairing.

**Theorem 1.50 (The left S3 action sends each actual ideal vertex to the permuted axis).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.cusp_action`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.cusp_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The left S3 action sends each actual ideal vertex to the permuted axis.

**Theorem 1.51 (Literal odd triangle in the dual graph).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.odd_dual_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.odd_dual_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal odd triangle in the dual graph.

**Theorem 1.52 (No orientation assignment reverses all paired physical faces).**

Lean statement: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.no_cell_orientation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.no_cell_orientation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No orientation assignment reverses all paired physical faces.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Axis`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Cell`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Dart`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.EdgeState`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.LinkStep`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Signs`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.Square`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.act`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.all_cusp_permutations`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axisPerm`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.axis_action`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.bit`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.clear`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.cusp_action`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeClass`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeKey`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeNext`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOccurrence`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeOrbit`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edgeStates`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_class_consistency`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.edge_reverse_same_orbit`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.equivariant_faces`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.every_square_reachable`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.face_pairing`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.flip`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_corner_links`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_link_sides`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.four_sector_edges`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.inv`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.left`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkClosure_sound`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkCorner`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkNeighbors`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.linkVertexClasses`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_cell_counts`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.link_connectivity`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mate`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mateOrbit`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mkSign`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.mul`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.no_cell_orientation`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.odd_dual_triangle`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.oriented_square_links`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.parity`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.reverseEdge`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.shift`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.six_edges_per_axis`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.square`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareSign`
- Truth anchor: `D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable.squareTransition`
