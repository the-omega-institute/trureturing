# Activity polynomials from nearest lattice partitions

## Abstract

Nearest activity interval partitions of the same constant-total family give equal integer polynomials.

Tóthmérész's journal Theorem 15 compares activity polynomials through a Crapo partition. Theorem 32 and Corollary 33 apply that comparison to emerald embedding activities. Here the series comparison takes two nearest activity partitions of the same finite family as inputs. For the violet current-edge order in Conjecture 55 (arXiv v2 Conjecture 5.2), the required geometric input is the partition determined by the violet Jaeger tours.

**Theorem 1.1 (The one-coordinate series).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

A positive displacement contributes a power of u and a negative displacement contributes a power of v indexed by its magnitude. The center contributes one. If the increasing side is active, add u times the inverse of 1 − u. If the decreasing side is active, add v times the inverse of 1 − v. These sums use extended nonnegative real arithmetic.

**Theorem 1.2 (Summing a product of coordinate weights).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_pi_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_pi_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

For finitely many coordinates, the extended nonnegative real sum over tuples of the product of the coordinate weights equals the product of the separate sums.

**Theorem 1.3 (Distances to tied centers).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.directionalDistances_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.directionalDistances_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

The sum of the increasing and decreasing distances is the Manhattan distance. Their difference is the coordinate total of the lattice point minus the total of the center. If two centers have equal totals and are at the same Manhattan distance from the point, the increasing distances and the decreasing distances agree.

**Theorem 1.4 (The series of an activity partition).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.lattice_tsum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.lattice_tsum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

Take a finite family H of integer vectors on a finite coordinate set. Each activity box permits decreases on internally active coordinates and increases on externally active coordinates, with zero displacement always allowed. Suppose each lattice point lies in exactly one box and choose its center. The sum over the lattice of u raised to the increasing distance times v raised to the decreasing distance equals the sum over H of the products of the one-coordinate series. Translating each box by its center identifies its lattice points with independent allowed displacements.

**Theorem 1.5 (Equality of the integer activity polynomials).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.polynomial_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.polynomial_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

Let both box families partition the integer lattice and let each assigned center minimize Manhattan distance among the members of the same finite family H. Assume all members of H have the same coordinate total. The two choices of center at each point then give equal directional distances, so the lattice sums agree. The polynomial sums the products of the factors 1, X, Y, and X + Y − 1 over H, using X for internal activity and Y for external activity. For u and v in [0, 1), its real evaluation at X = 1/(1 − v) and Y = 1/(1 − u) equals the factor sum. Every X and Y greater than one is attained by this substitution. Equality on that product of infinite sets gives equality of the real polynomials, and the injective coefficient map from the integers to the reals gives equality over the integers.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.directionalDistances_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.lattice_tsum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.polynomial_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_coordinate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.tsum_pi_product`
