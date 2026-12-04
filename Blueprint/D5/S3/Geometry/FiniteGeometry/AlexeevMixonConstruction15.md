# Cubic recurrence coefficients for Singer difference sets

## Abstract

An exact criterion and count for the coefficient triples in Construction 15.

Let K be a finite field of size q. The recurrence for a coefficient triple a starts at x(0) = x(1) = 0 and x(2) = 1, with x(n+3) = a₁ x(n+2) + a₂ x(n+1) + a₃ x(n). The polynomial characteristic(a) is X³ − a₁ X² − a₂ X − a₃. For v = q² + q + 1 the ordered pair of residues represented by ((b+r) mod v, b) has difference r. Its two entries belong to the zero set exactly when both displayed sequence values vanish.

**Theorem 1.1 (Classification by root classes).**

$$\forall K : \operatorname{Type}, [\operatorname{Field}\left(K\right)], [\operatorname{Fintype}\left(K\right)], \forall L : \operatorname{Type}, [\operatorname{Field}\left(L\right)], [\operatorname{Algebra}\left(K, L\right)], \forall a : K \times K \times K, (\operatorname{finrank}\left(K, L\right) = 3) \Rightarrow (((\forall n : \mathbb{N}, (\operatorname{seq}\left(a, n + \operatorname{card}\left(K\right)^{2} + \operatorname{card}\left(K\right) + 1\right) = 0) \Leftrightarrow (\operatorname{seq}\left(a, n\right) = 0)) \land (\forall r : \mathbb{N}, ((0 < r) \land (r < \operatorname{card}\left(K\right)^{2} + \operatorname{card}\left(K\right) + 1)) \Rightarrow (\exists! b : \mathbb{N}, (b < \operatorname{card}\left(K\right)^{2} + \operatorname{card}\left(K\right) + 1) \land ((\operatorname{seq}\left(a, b\right) = 0) \land (\operatorname{seq}\left(a, \operatorname{mod}\left(b + r, \operatorname{card}\left(K\right)^{2} + \operatorname{card}\left(K\right) + 1\right)\right) = 0))))) \Leftrightarrow (\forall x : L, (\operatorname{aeval}\left(x, \operatorname{characteristic}\left(a\right)\right) = 0) \Rightarrow (\exists u : L^{\times}, (\operatorname{val}\left(u\right) = x) \land (\operatorname{zpowers}\left(\operatorname{unitClass}\left(K, L, u\right)\right) = \operatorname{top}))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15.success_iff_every_root_generates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Alexeev and Dustin G. Mixon (2025). *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*. DOI: [10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804). URL: <https://arxiv.org/pdf/2510.19804v2#page=7>.

*Acknowledgement.* Marshall Hall (1938). *An isomorphism between linear recurring sequences and algebraic rings*. DOI: [10.1090/S0002-9947-1938-1501967-8](https://doi.org/10.1090/S0002-9947-1938-1501967-8). URL: <https://archive.org/details/sim_american-mathematical-society-transactions_july-december-1938_44/page/214/mode/2up>.

*Acknowledgement.* James Singer (1938). *A theorem in finite projective geometry and some applications to number theory*. DOI: [10.1090/s0002-9947-1938-1501951-4](https://doi.org/10.1090/s0002-9947-1938-1501951-4). URL: <https://doi.org/10.1090/s0002-9947-1938-1501951-4>.

*Commentary.*

The coefficient triple succeeds if its zero indicator has period v and each nonzero residue has exactly one ordered difference representation by zeros. In each degree-three extension L of K, this is equivalent to every root being the value of a unit whose class generates the quotient of L units by the image of K units. The degree condition makes L finite. A base-field root either has no unit representative or gives the identity class in a quotient of order v > 1. Thus the root condition implies irreducibility, and the irreducible cubic has a root in L. Projective order is a further constraint on irreducible cubics. A finite-field computation outside Lean verifies that X³ + X + 1 has no root over K = GF(4) and that its roots in the cubic extension have projective order 7. Taking L = K makes the all-roots condition vacuously true. In the cubic extension the quotient has order v = 21, so order 7 is too small to generate it. The corresponding triple (0, 1, 1) therefore fails the recurrence criterion, showing that dropping the degree hypothesis breaks the equivalence.

**Theorem 1.2 (Number of successful coefficient triples).**

$$\forall K : \operatorname{Type}, [\operatorname{Field}\left(K\right)], [\operatorname{Fintype}\left(K\right)], \operatorname{card}\left(\operatorname{Successful}\left(K\right)\right) = \frac{(\operatorname{card}\left(K\right) - 1) \cdot \operatorname{totient}\left(\operatorname{card}\left(K\right)^{2} + \operatorname{card}\left(K\right) + 1\right)}{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15.card_successful` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Alexeev and Dustin G. Mixon (2025). *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*. DOI: [10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804). URL: <https://arxiv.org/pdf/2510.19804v2#page=7>.

*Acknowledgement.* Marshall Hall (1938). *An isomorphism between linear recurring sequences and algebraic rings*. DOI: [10.1090/S0002-9947-1938-1501967-8](https://doi.org/10.1090/S0002-9947-1938-1501967-8). URL: <https://archive.org/details/sim_american-mathematical-society-transactions_july-december-1938_44/page/214/mode/2up>.

*Acknowledgement.* James Singer (1938). *A theorem in finite projective geometry and some applications to number theory*. DOI: [10.1090/s0002-9947-1938-1501951-4](https://doi.org/10.1090/s0002-9947-1938-1501951-4). URL: <https://doi.org/10.1090/s0002-9947-1938-1501951-4>.

*Commentary.*

Successful(K) is the set of all triples in K cubed satisfying the same zero-period and ordered-difference conditions. The cyclic quotient contributes Euler's totient of its order as the number of generators. Every generator has q − 1 lifts, and each successful cubic has exactly three roots in the cubic extension. The displayed division is natural-number division and is exact.

A zero period forces the companion operator to return as a scalar. Uniqueness of differences makes v the first positive return. A base-field root would place the normalized orbit in an affine plane with only q² points. In the irreducible case a full projective orbit gives one point in the intersection of two distinct zero planes, as in the Singer construction. Hall's reduced-cycle calculation gives the prime-field predecessor of the zero-pair count. The classification concerns triples of this recurrence. Classifying arbitrary cyclic perfect difference sets is a separate question.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15.card_successful`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15.success_iff_every_root_generates`
