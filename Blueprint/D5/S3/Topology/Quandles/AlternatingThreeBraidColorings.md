# Alternating Three-Strand Braid Colorings

## Abstract

Polynomial gcds count the closed affine colorings of all powers of the alternating three-strand braid.

**Definition 1.1 (Alternating Artin word).**

Lean statement: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.alternatingWord`

*Formalization.* `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.alternatingWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive first crossing follows the negative second crossing.

**Definition 1.2 (Quadratic on the difference space).**

Lean statement: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.differencePolynomial`

*Formalization.* `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.differencePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the scalar unit t, put τ = 1 − t − t⁻¹. The difference polynomial is X² − τX + 1.

**Theorem 1.3 (Exact count at every natural power).**

$$\operatorname{C}\left(n\right) = q^{1 + \operatorname{deg}\left(\operatorname{gcd}\left(f, \operatorname{S}\left(n\right)\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a finite field of cardinality q, t a unit of K, and n a natural number. The affine quandle action is x + t(y − x). Here C(n) counts the actual closed colorings of the nth power of the alternating Artin word, f is the difference polynomial, and S(n) is the sum of X to powers 0 through n−1. The empty sum is zero.

In coordinates (y,d,e) = (y,x−y,t(z−x)), a traversal sends (y,d,e) to (y+d,e,−d+τe). Write R for the map on (d,e). After n traversals, the first coordinate shifts by the first component of S(n)(R)(d,e). If a color triple closes, R fixes S(n)(R)(d,e) by the geometric-sum identity. The first row of R then forces the second component of that vector to vanish as well. Conversely, a vector in the kernel of S(n)(R) produces a closed coloring for every y.

The vector (0,1) and its image (1,τ) give cyclic coordinates with modulus f. In K[X]/(f), the kernel of multiplication by S(n) is represented by multiples of f divided by the gcd, with the multiplier taken modulo the gcd itself. Thus the kernel dimension is the degree of the gcd, including degree zero.

**Theorem 1.4 (Least period of the positive count sequence).**

$$\operatorname{Period}\left(C, k\right) \iff \operatorname{Divides}\left(\operatorname{order}\left(M\right), k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_period_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let M be the Artin action of the alternating word on all three colors. For a natural k, the period condition is C(n+k) = C(n) for every positive n. The positive periods are exactly the positive multiples of the order of M.

A power attains q³ colorings precisely when it fixes every triple. Any period preserves that full count at the order of M, so the shifted power is also the identity. Conversely, adding a multiple of the order preserves the acting permutation.

**Theorem 1.5 (Counts at the repeated root 1).**

Lean statement: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_two`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If τ = 2, the quadratic is (X−1)². In odd characteristic p, the count is q³ when p divides n and q otherwise. In characteristic two it is q³ when 4 divides n, q² when 2 divides n and 4 does not divide n, and q for odd n. In characteristic two the identity S(2m) = (X−1)S(m)² identifies when the second factor of X−1 appears.

**Theorem 1.6 (Counts at the repeated root −1).**

Lean statement: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_neg_two`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_neg_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If τ = −2 in odd characteristic p, the quadratic is (X+1)². Odd powers have q closed colorings. Even powers have q², rising to q³ when p also divides n. The factor X+1 divides S(n) exactly when n is even, and its square divides S(n) exactly when n is even and p divides n.

**Theorem 1.7 (Counts at distinct reciprocal roots).**

Lean statement: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_separable`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_separable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the difference quadratic is separable and a is one of its roots in a field extension of K. Its roots are a and the inverse of a. Both have the same order, and neither is 1. Their linear factors divide the geometric sum together precisely when the order divides n. The count is q³ on those powers and q otherwise.

## References

- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.alternatingWord`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_eq`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_period_iff`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_separable`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_neg_two`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.coloring_count_trace_two`
- Truth anchor: `D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.differencePolynomial`
- Dependency: [D5/S3/Topology/Quandles/AffineClosedColoringSpectrum](AffineClosedColoringSpectrum.md)
