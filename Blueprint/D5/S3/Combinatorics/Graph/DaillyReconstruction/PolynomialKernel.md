# The Integer Incidence Kernel for Arm Lengths 1, 4, and 20m+7

## Abstract

The zero branch-incidence sum forces all coordinates to vanish when the third weight on the four-vertex arm lies between −1 and 1.

The arm contribution uses the rooted incidence formula with a common factor X removed. Clearing the square of 1−X gives an equation involving the long-arm polynomial and its reflection. With N=20m+8, eliminating the reflection shows that the resulting short-arm polynomial equals X times the long-arm polynomial times (1+X)(1−X^4)(1−X^5).

**Definition 1.1 (Five short-arm weights).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.ShortArms`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.ShortArms` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer a is on the length-one arm. The integers b, c, d, and e are the weights on the length-four arm in increasing distance from the center.

**Definition 1.2 (Integer geometric polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.geom`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.geom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For n natural, geom(n) sums X^k over 0 ≤ k < n in the integer polynomial ring.

**Definition 1.3 (Weighted branch incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.branchIncidence`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.branchIncidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For v on Fin(L) and an integer polynomial P for the other arms, the term at i is v(i) times the sum of geom(i.val+1)geom(L−i.val) and X^(i.val+1)geom(L−i.val)P. The branch contribution sums these terms.

**Definition 1.4 (Three branch contributions).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidenceSum`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidenceSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For lengths 1, 4, and L, the respective other-arm factors are geom(5)geom(L+1), geom(2)geom(L+1), and geom(2)geom(5). The center weight has already been removed.

**Theorem 1.5 (Vanishing of all arm weights).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidence_coordinates_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidence_coordinates_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every tuple s of five integer weights, natural m, and integer weights v on Fin(20m+7), assume incidenceSum(s,v)=0 and −1 ≤ s.d ≤ 1. Then s.a, s.b, s.c, s.d, s.e and every v(i) are zero. Remainders modulo X²+1, 1+X+X²+X³+X⁴ and (X+1)² force the short weights to be (−e,−e,2e,−2e,e). The bound on d and integrality force e=0. The elimination identity and the nonzero polynomial factor then force the long-arm polynomial and its individual coordinates to vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.ShortArms`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.branchIncidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.geom`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidenceSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.incidence_coordinates_zero`
