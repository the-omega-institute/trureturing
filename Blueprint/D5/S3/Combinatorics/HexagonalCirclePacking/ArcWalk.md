# Six oriented arcs of the hexagonal packing

## Abstract

Walks begin at translated tangencies of radius-two disks. Every letter specifies one of the six left-to-right circular arcs.

**Definition 1.1 (Arc).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Arc`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Arc` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The six types U, F, D, barred U, barred F and barred D specify the owning semicircle and translated endpoints.

**Definition 1.2 (Port).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Port`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Port` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The X port is a horizontal tangency. L and R are the two odd-height congruence classes of diagonal tangencies.

**Definition 1.3 (Vertex).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Vertex`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

A vertex records an integer abscissa, a nonnegative height in units of √3 and its tangency port.

**Definition 1.4 (ArcEdge).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcEdge`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcEdge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

All six edges increase abscissa. Each diagonal increases it by one and each horizontal arc by two.

**Definition 1.5 (ArcTrace).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcTrace`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcTrace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The trace records each starting vertex and the final endpoint separately.

**Theorem 1.6 (append).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.7 (origin).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.8 (ArcValid).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcValid`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcValid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Nonempty words start at the fixed horizontal tangency and finish on the horizontal axis.

**Definition 1.9 (source).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.source`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.source` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.10 (target).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.target`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.target` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.11 (trace unique).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.12 (increases x).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.increases_x`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.increases_x` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.13 (x le).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.14 (x lt).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.15 (PackingPoint).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PackingPoint`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PackingPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.16 (point).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.point`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.point` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.17 (PaperCenter).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperCenter`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperCenter` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The centre IDs have the form (2 + 4m + 2k, 2k) with integer indices m and k.

**Theorem 1.18 (paperCenter iff).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperCenter_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperCenter_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.19 (paperStartOffset).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperStartOffset`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperStartOffset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

In the order U, F, D, barred U, barred F and barred D the start offsets are (−2,0), (−1,1), (1,1), (1,−1), (−1,−1) and (−2,0).

**Definition 1.20 (paperFinishOffset).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperFinishOffset`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperFinishOffset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

In the same order the finish offsets are (−1,1), (1,1), (2,0), (2,0), (1,−1) and (−1,−1). The southeast arcs descend as drawn on page 2 and used by the matching returns in equations (7) and (8), despite the prose saying every diagonal increases height.

**Definition 1.21 (offsetPoint).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.offsetPoint`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.offsetPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.22 (PaperArcEndpoints).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperArcEndpoints`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperArcEndpoints` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Both endpoints use offsets of the same radius-two disk and one oriented arc.

**Definition 1.23 (PaperPort).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperPort`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperPort` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.24 (paperPort).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperPort`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperPort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.25 (arcEdge iff paperArcEndpoints).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcEdge_iff_paperArcEndpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcEdge_iff_paperArcEndpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.26 (vertex paperPort).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.vertex_paperPort`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.vertex_paperPort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.27 (paperOnCircle).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperOnCircle`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperOnCircle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.28 (paperVertexCircles).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.29 (paperVertexCircles exact).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Exactly two disks pass through each reachable vertex, including a disk that owns neither incident arc.

**Definition 1.30 (paperArcOwner).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperArcOwner`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperArcOwner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.31 (PaperEndpointWalk).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperEndpointWalk`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperEndpointWalk` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Concatenate exactly the translated arc types with nonnegative endpoint heights. The real-plane graph is subsequently proved to stay in the quarter plane.

**Theorem 1.32 (paperEndpointWalk iff arcTrace).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperEndpointWalk_iff_arcTrace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperEndpointWalk_iff_arcTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.33 (arcValid iff paperEndpointWalk).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcValid_iff_paperEndpointWalk`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcValid_iff_paperEndpointWalk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The port-labelled walk and the translated endpoint walk give the same independent arc-word carrier.

**Theorem 1.34 (trace first vertex).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_first_vertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_first_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.35 (origin paperPort).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin_paperPort`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin_paperPort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

## References

- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Arc`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcEdge`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcTrace`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.ArcValid`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PackingPoint`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperArcEndpoints`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperCenter`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperEndpointWalk`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.PaperPort`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Port`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.Vertex`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.append`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcEdge_iff_paperArcEndpoints`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.arcValid_iff_paperEndpointWalk`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.increases_x`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.offsetPoint`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.origin_paperPort`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperArcOwner`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperCenter_iff`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperEndpointWalk_iff_arcTrace`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperFinishOffset`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperOnCircle`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperPort`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperStartOffset`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.paperVertexCircles_exact`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.point`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.source`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.target`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_first_vertex`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.trace_unique`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.vertex_paperPort`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_le`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk.x_lt`
- Dependency: [D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration](../VincularStack/SchroderPathEnumeration.md)
