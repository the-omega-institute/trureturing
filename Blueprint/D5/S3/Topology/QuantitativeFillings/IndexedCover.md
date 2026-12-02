# Common-vertex indexed nerve and canonical lifts

## Abstract

Common-vertex indexed nerve and canonical lifts

**Theorem 1.1 (An actual nerve triangle has a counted source simulation).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/IndexedCover.lifted_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/IndexedCover.lifted_triangle` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The nerve keeps every member index, including indices whose subcomplexes happen to coincide. A face has one common source vertex. Pairwise points are chosen from the unordered pair of indices, which is a singleton when the indices agree. This gives symmetric choices and strictly reversed lifts. Nonempty members admit intrinsic paths of length at most D1, their pair intersections admit intrinsic paths of length at most D2, and supported member loops up to length 2 D1 + 2 D2 + 1 admit ambient contractions costing at most R genuine triangles.

Center-to-intersection paths lie in the actual members. For each actual nerve face on three indices, pair-intersection paths to a common source vertex supply the three-short-loop construction. The first two lifted edges deform to the third with at most 3 R triangles, including repeated-index cases. No global finiteness or connectedness is assumed.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/IndexedCover.lifted_triangle`
- Dependency: [D5/S3/Topology/QuantitativeFillings/ThreeShortLoops](ThreeShortLoops.md)
