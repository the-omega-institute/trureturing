# The weighted eight-cycle tensor factor

## Abstract

A concrete signed four-cube eight-cycle supplies a positive polynomial Gram eigenvector and an incidence tensor construction.

Coordinates are ordered from the least significant binary bit. The high vertices are 0, 9, 10, 12 and the middle vertices are 1, 2, 13, 14. With axis weights a, b, c, d, the switched incidence has rows (a,b,0,0), (d,0,c,0), (0,d,0,c), (0,0,a,b). The incidence product with a two-axis factor gives the six-axis polynomial Gram eigenvector below.

**Theorem 1.1 (Gram identity for product incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_incidence_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_incidence_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite high and middle index types over a commutative semiring, the product incidence has columns indexed by the disjoint union of middle-by-high and high-by-middle pairs. Splitting the column sum proves that its Gram matrix is the Kronecker sum of the two factor Gram matrices. The identity requires no spectral or positivity assumption.

**Theorem 1.2 (Adding Gram eigenvalues).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_gram_eigenvector`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_gram_eigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If u and v are factor Gram eigenvectors with scalar eigenvalues s and t, their entrywise tensor is a product Gram eigenvector with eigenvalue s+t. This statement holds over every commutative semiring, including zero vectors and degenerate index types.

**Theorem 1.3 (Strictly positive tensor lift).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_positive_gram_eigenvector`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_positive_gram_eigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the reals, strictly positive factor vectors give a strictly positive product vector at the sum eigenvalue. Positivity is imposed on every entry; no normalization or square root is required.

**Theorem 1.4 (An induced cycle in the four-cube).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.induced_eight_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.induced_eight_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cyclic list 0, 1, 9, 13, 12, 14, 10, 2 is injective. Two listed vertices differ in exactly one coordinate precisely when their cyclic indices are consecutive. This checks the actual embedding, including the absence of chords.

**Theorem 1.5 (The actual Huang signs).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_cube_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_cube_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed incidence is defined by coordinate flips of the actual cube vertices and the existing Huang flipSign. In the repository convention a false prefix bit contributes a minus sign. Consequently the high switching signs are (+,+,-,-) and the middle switching signs are (+,-,-,+). Switching gives exactly the displayed matrix for every weighting in every commutative ring. The signs differ from the true-prefix convention by the coordinate parity correction.

**Theorem 1.6 (A polynomial Gram eigenvector).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_cycle_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_cycle_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Writing A=a squared+b squared and B=c squared+d squared, the vector (Ad,Ba,Bb,Ac) satisfies N times its transpose applied to the vector equals (A+B) times the vector. The polynomial identity holds over a commutative semiring and is obtained by explicit multiplication.

**Theorem 1.7 (Positivity for all positive weights).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_vector_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_vector_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For strictly positive real axis weights, all four entries of the polynomial vector are strictly positive. Thus the identity supplies a nonzero Gram eigenvector for every positive weighting, rather than only for one numerical specialization.

**Theorem 1.8 (The actual six-cube shores).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_cube_geometry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_cube_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Append H2=(0,3) to H4 for the high shore. The middle shore is the disjoint union of (1) times H4 and H2 times M4. The resulting cube maps are injective and have disjoint ranges. Every high vertex has three middle neighbors and every middle vertex has two high neighbors.

**Theorem 1.9 (Signed incidence of the six-axis product).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_six_cube_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_six_cube_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With weights p,q on the first two axes, appending the four-axis weights produces the actual signed six-cube incidence. The explicit product switching signs turn it into productIncidence applied to the column (p,q) and the displayed four-axis matrix.

**Theorem 1.10 (Universal positive six-axis saturation).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_axis_positive_saturation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_axis_positive_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product has eight high rows and twelve middle columns. For every strictly positive p,q,a,b,c,d, the tensor of (p,q) with (Ad,Ba,Bb,Ac) is strictly positive and its Gram eigenvalue is the sum of all six squared weights.

The construction stops at the six-cube factor. An outer three-axis star, a 72-vertex cubic nine-cube support, balance of that full support, an ambient nine-axis eigenvector and equivalence to census witness 131 are not asserted by this module.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_cycle_gram`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.eight_vector_positive`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.induced_eight_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_gram_eigenvector`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_incidence_gram`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.product_positive_gram_eigenvector`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_axis_positive_saturation`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.six_cube_geometry`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_cube_incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor.switched_six_cube_incidence`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
