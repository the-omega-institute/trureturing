# The two-vertex factor of the boundary polynomial

## Abstract

The boundary polynomial of the complete graph on two vertices detects its connected components in any finite simple graph. The highest dividing power is the number of those components.

**Theorem 1.1 (The complete graph on two vertices detects its components).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_dvd_boundaryPolynomial_iff_exists_K2_component`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_dvd_boundaryPolynomial_iff_exists_K2_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Walter Carballosa, Marcos Masip, and Francisco A. Reyes (2027). *On the boundary polynomial of a graph*. DOI: [10.1016/j.disc.2026.115380](https://doi.org/10.1016/j.disc.2026.115380). URL: <https://arxiv.org/abs/2505.04092v1>.

*Commentary.*

For a finite simple graph G, sum one monomial over each vertex subset S. The exponent of x counts the vertices outside S adjacent to S, and the exponent of y is the size of S. The resulting polynomial B_G lies in ℤ[x][y]. The four subsets of the complete graph K₂ give B_K₂ = 1 + 2xy + y². The theorem says B_K₂ divides B_G exactly when some connected component of G is isomorphic to K₂.

This gives K₂ as a witness for the reported existential formulation of journal Problem 4.3. Carballosa, Masip and Reyes already recover the number m₂ of K₂ components as B₀,₂ minus the number of unordered pairs drawn from B₀,₁ isolated vertices, in preprint Theorem 2.2(vii). The factor criterion uses divisibility of the full bivariate polynomial.

**Theorem 1.2 (Exact dividing powers in characteristic zero).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_pow_dvd_extendCoeffs_boundaryPolynomial_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_pow_dvd_extendCoeffs_boundaryPolynomial_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Walter Carballosa, Marcos Masip, and Francisco A. Reyes (2027). *On the boundary polynomial of a graph*. DOI: [10.1016/j.disc.2026.115380](https://doi.org/10.1016/j.disc.2026.115380). URL: <https://arxiv.org/abs/2505.04092v1>.

*Commentary.*

Let R be a characteristic-zero commutative ring with identity, and extend the integer coefficients of B_G to R. For every finite simple graph G and every natural number r, the r-th power of 1 + 2xy + y² divides the extended polynomial in R[x][y] exactly when r is at most m₂(G). This includes r = 0 and the empty graph, for which B_G = 1 and m₂(G) = 0.

In a connected graph on n vertices, the empty and full subsets give B_G(0,y) = 1 + yⁿ. Divisibility by the two-vertex factor forces n ≡ 2 modulo 4. At y = 1 both the polynomial and its y-derivative have even coefficients under the divisibility assumption. When n > 2, relative complementation outside a fixed one- or two-element deletion pairs the admissible subsets. Counting the same incidences by subsets then shows that the x coefficient in the derivative plus the x² coefficient in the polynomial is congruent to the number of vertex pairs modulo 2. That number is odd for n ≡ 2 modulo 4.

The two-vertex factor is prime over the integers. The component product therefore adds one to its exponent for each K₂ component. Monic division in y and injectivity of the coefficient map from ℤ transport the exact power criterion to R. In characteristic two, two isolated vertices give B_G = 1 + y², which equals the image of the factor despite m₂(G) = 0.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_dvd_boundaryPolynomial_iff_exists_K2_component`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.factor_pow_dvd_extendCoeffs_boundaryPolynomial_iff`
