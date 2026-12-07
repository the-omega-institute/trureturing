# Majority C-colouring of odd-height cylinders

## Abstract

An odd-height cylinder has one more majority class than the number of paired-row blocks.

**Theorem 1.1 (The exact majority C-chromatic number).**

$$\forall m \in \mathrm{Nat},\; \forall t \in \mathrm{Nat},\; 4 \le m \Rightarrow \left(1 \le t \Rightarrow \operatorname{oddCylinderNumber}\left(m, t\right) = 1 + t \cdot \left\lfloor\frac{m}{2}\right\rfloor\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Products/OddCylinderMajority.oddCylinderNumber_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* ZeHua Lu (2026). *Exact majority C-colourings of balanced Hamming graphs and grids*. DOI: [10.48550/arXiv.2609.31674](https://doi.org/10.48550/arXiv.2609.31674). URL: <https://arxiv.org/abs/2609.31674v1>.

*Acknowledgement.* Csilla Bujtás; Magda Dettlaff; Hanna Furmańczyk; Aleksandra Laskowska (2026). *Majority C-coloring in Cartesian products*. DOI: [10.48550/arXiv.2608.27669](https://doi.org/10.48550/arXiv.2608.27669). URL: <https://arxiv.org/abs/2608.27669v1>.

*Commentary.*

Take the Cartesian product of the cycle on m vertices and the path on 2t+1 vertices, with m at least four and t at least one. The majority C-chromatic number is the largest number of colours in a surjective colouring in which each vertex has at least half of its neighbours in its own colour. The ambient degrees are three and four, so the majority condition is equivalent to internal degree at least two at every vertex. Colours may have disconnected classes.

A class uses a budget in each row equal to half of its size in that row, rounded down. The total in a row is at most half the cycle length, rounded down. If the lowest occupied row of a class is full, it supplies at least two budget units. Otherwise there are vertices at the two orientations of the boundary of that row slice. They are distinct because a lowest-row vertex with both horizontal neighbours missing would have at most one same-colour neighbour. Each forces a vertex directly above it. The two consecutive rows then supply at least one unit each.

If any class contains a full row, that class uses at least half the cycle length rounded down, and all other classes use at least two units each. If all classes lack a full row, every class uses a unit in one of the t odd-indexed rows. Both cases give the claimed upper bound.

The attaining colouring gives the final row one colour, pairs the other rows consecutively starting with rows zero and one, and uses a separate colour for each product of a row pair and a two-column interval. At odd width the last interval contains three columns. Each block vertex has a horizontal and a vertical neighbour in its class, and the final row has the two cycle neighbours.

For the cylinder formed by the nineteen-cycle and the eleven-vertex path, the five row pairs each supply nine classes and the final row supplies one. This resolves the case singled out in Lu's Section 7 with value 46.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Products/OddCylinderMajority.oddCylinderNumber_eq`
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/TreePathCuts](../LinearForests/TreePathCuts.md)
