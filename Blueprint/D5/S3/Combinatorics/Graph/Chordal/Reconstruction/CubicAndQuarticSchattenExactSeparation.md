# Exact cubic and quartic Jung bounds and the two Schatten separations

## Abstract

Sharp powered Jung bounds for real cubic and five-site quartic coordinate spaces. One family of four symmetric integer matrices separates the real and complex Schatten four-site bounds at both exponents four and six.

All centers are ambient and lists may repeat sites. The proofs formalize the finite-dimensional statements in C433, Section 3 and Appendix B. The real costs are powers of coordinate norms. The Schatten costs use ordinary unnormalized trace.

**Theorem 1.1 (The real cubic bound for every list size).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Minimize the maximum cubed cost and choose probability weights supported on the maximal sites. Coordinatewise stationarity cancels the signed terms in the scalar cubic inequality. If F is the powered radius and P is the sum of squared weights, the weighted unordered pair cost lies between (1 + 2P)F and (1 − P)D/2 for the powered diameter D. Cauchy–Schwarz gives P ≥ 1/k and yields the coefficient (k − 1)/(2(k + 2)).

**Theorem 1.2 (The ordered-pair cloud attains the cubic bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each ordered pair of distinct labels, place +1 at its first site and −1 at its second site. Each site uses 2(k − 1) coordinates. A pair differs by magnitude two in two coordinates and magnitude one in 4(k − 2), giving powered diameter 4(k + 2). Pairing the opposite entries bounds the uniform cost at every center by its value at zero.

**Theorem 1.3 (The five-site real quartic upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the shared quartic side estimate at λ = 107/200. A radius power above 2D/11 forces P < 1/5 + (5/4)(7/40)², and Cauchy–Schwarz on the other four weights gives μᵢ > 1/40. Cube balance and positivity of the coordinate coefficients give a second-moment term of at least 2F/5. The weighted pair cost is then at least 11F/5 and at most 2D/5.

**Theorem 1.4 (Quartic attainment in twenty coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordered-pair cloud has quartic site cost eight and distinct pair cost forty-four. Opposite coordinate entries give cube balance and minimize the uniform cost at the origin.

**Theorem 1.5 (The four-site real sextic upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the midpoint of the coordinate maximum and minimum on each coordinate. Each powered residual is bounded by one sixty-fourth of the sum of the three other powered coordinate distances from the site. Summing coordinates and using the diameter gives 3/64.

**Theorem 1.6 (The improved quartic Schatten lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the four even-product sign rows to the three symmetric integer generators of order four. Their site cost is 288 and distinct pair cost is 1792. The existing quartic trace tangent and Hermitian-part contraction apply through zero padding. The cubes sum to zero, so averaging the tangent bounds gives a maximum cost at least 288 at every complex center.

**Theorem 1.7 (The sextic Schatten separation).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same sites, the sixth-power traces are 3456 and the pair traces are 53248. Trace cyclicity expresses the Hermitian-part contraction and the second derivative of the Hermitian sextic trace in sums of squared Frobenius norms. The fifth powers sum to zero, so the averaged tangent bound gives the radius power 3456 against every complex center. The ratio 27/416 exceeds the real upper bound 3/64 in every finite dimension.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_attainment`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l3_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower`
