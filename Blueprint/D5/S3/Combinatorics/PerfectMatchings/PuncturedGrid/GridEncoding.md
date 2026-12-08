# Board cells and primal and dual edge labels

## Abstract

Perfect matchings of the punctured board correspond to supported bijections from black cells to live white cells.

**Definition 1.1 (Board cells).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Cell`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural p and q, this type is Fin (2p + 1) times Fin (2q + 1), the zero-based positions of the original board.

**Definition 1.2 (Primal vertices).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Primal`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Primal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The type Fin (p + 1) times Fin (q + 1) indexes the white board cells with two odd one-based coordinates.

**Definition 1.3 (Bounded faces).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.FaceCell`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.FaceCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The type Fin p times Fin q indexes the white board cells with two even one-based coordinates. A face indexed by the zero-based pair (i, j) lies at the one-based board cell (2(i + 1), 2(j + 1)).

**Definition 1.4 (Dual vertices).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Dual`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Dual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An optional bounded face represents a vertex of the dual grid. A present index names a bounded face, and none names the exterior face.

**Definition 1.5 (Black labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Black`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Black` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Black labels are the disjoint sum of Fin (p + 1) times Fin q and Fin p times Fin (q + 1). The first summand indexes horizontal primal edges and the second indexes vertical primal edges. Each label also indexes the dual edge crossing that primal edge.

**Definition 1.6 (Live white endpoints).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.White`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.White` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seok Hyun Byun and Wayne Goddard (2025). *A Note on One-Hole Domino Tilings of Squares and Rectangles*. URL: <https://arxiv.org/abs/2502.05918v2>.

*Commentary.*

For a deleted bounded face z, the live white types are the disjoint sum of all primal vertices and the bounded faces other than z. These are the cells of Byun and Goddard's majority checkerboard color that survive the deletion.

**Definition 1.7 (Board position of a face).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceCell`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Send a bounded face with zero-based coordinates (i, j) to the board cell with zero-based coordinates (2i + 1, 2j + 1).

**Definition 1.8 (Board position of a black label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.blackCoord`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.blackCoord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Map a left-summand label (i, j) to the zero-based board coordinates (2i, 2j + 1), and a right-summand label to (2i + 1, 2j).

**Definition 1.9 (Board cells outside the hole).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.LiveCell`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.LiveCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a given z, take the subtype of original board cells unequal to faceCell z.

**Definition 1.10 (Dual face lookup).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceAt`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural indices i and j and face dimensions p and q, return the bounded face (i, j) when i is less than p and j is less than q. Return the exterior face otherwise.

**Definition 1.11 (Primal endpoints of a label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A left-summand label (i, j) has ordered endpoints (i, j) and (i, j + 1). A right-summand label has ordered endpoints (i, j) and (i + 1, j). All coordinates are zero-based primal indices.

**Definition 1.12 (Dual endpoints of a label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Across a left-summand label (i, j), the ordered dual endpoints are the faces at (i − 1, j) and (i, j). Across a right-summand label they are the faces at (i, j − 1) and (i, j). A position outside the face rectangle denotes the exterior, including an index of minus one.

**Theorem 1.13 (Distinct primal ends).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every black label, the first and second primal endpoints are distinct.

**Theorem 1.14 (Distinct dual ends).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a rectangle admitting a bounded face index z and every black label, the two dual endpoints are distinct in the type that includes the exterior.

**Definition 1.15 (Unit board adjacency).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Adjacent`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Adjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two original board cells are adjacent if one coordinate agrees and the other differs by one.

**Definition 1.16 (Incidence with a live white endpoint).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailIncident`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailIncident` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed deleted face z and black label b, a live white endpoint is incident when it is either primal endpoint of b on the primal side, or when its underlying bounded face is either dual endpoint of b on the face side.

**Theorem 1.17 (Board adjacency is tail incidence).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.adjacent_iff_tailIncident`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.adjacent_iff_tailIncident` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every black label b and live white endpoint w at the given hole, the board position of b is adjacent to the board position of w exactly when TailIncident b w holds.

**Definition 1.18 (Punctured board graph).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardGraph`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The simple graph on LiveCell z joins precisely the cells whose original board positions satisfy Adjacent.

**Definition 1.19 (Supported tail assignments).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailAssignment`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailAssignment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed hole z, a tail assignment is a bijection from Black p q to White p q z that sends each black label to an incident live white endpoint.

**Definition 1.20 (Perfect matchings as tail assignments).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardMatchingEquiv`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardMatchingEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each z there is an equivalence between perfect matching subgraphs of boardGraph z and TailAssignment z. The forward map takes the white partner of each black label, and the inverse inserts the edges of the assignment.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Adjacent`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Black`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Cell`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Dual`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.FaceCell`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.LiveCell`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.Primal`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailAssignment`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.TailIncident`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.White`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.adjacent_iff_tailIncident`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.blackCoord`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardGraph`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.boardMatchingEquiv`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.dualEnds_ne`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceAt`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.faceCell`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.primalEnds_ne`
