# Finite-grid verification of graph polynomial coefficients

## Abstract

Coordinatewise interpolation recovers the graph polynomial coefficient from proper assignments alone.

**Theorem 1.1 (The graph coefficient on a grid).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.graphCoefficient_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.graphCoefficient_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a field, choose a grid at each vertex of cardinality one more than the target exponent. If the sum of these exponents is at least the edge count, the graph polynomial coefficient is the sum over the proper grid assignments of the product of edge differences divided by the product of the Lagrange denominators. Each undirected edge is oriented from its smaller to its larger vertex.

**Theorem 1.2 (Correctness of the verifier).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.verifyCoefficient_eq_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.verifyCoefficient_eq_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a graph on a finite ordinal, the verifier evaluates the same coefficient under the grid-size and total-degree conditions. Its recursion extends a proper assignment on the remaining vertices by a color distinct from the colors of its neighbors.

**Theorem 1.3 (Modular certificates for lists).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.listColoring_of_zmod_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.listColoring_of_zmod_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any natural number p, a nonzero graph polynomial coefficient over ZMod p gives a nonzero rational coefficient via the integer graph polynomial. The lists can use any color type because their finite union can be injected into the rationals. The rational Combinatorial Nullstellensatz gives a proper coloring of the encoded lists when each list is larger than its target exponent, and the injection transfers the coloring back to the original lists.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.graphCoefficient_eq_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.listColoring_of_zmod_coefficient`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.verifyCoefficient_eq_coeff`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial](SikoraGraphPolynomial.md)
