# Finite-height overlap in the signed depth-three corner plane

## Abstract

For every positive integer height budget, a primitive consecutive Fibonacci address attains the greatest squared normalized overlap of the specified depth-three signed-frame probes in the fixed observer metric.

Use the first repeated-corner branch at depth three of the integer edge-sum subdivision of the positive coordinate octant. The fixed rational metric has diagonal entries 1 and off-diagonal entries 1/4. The plane has orthonormal basis e=(1,0,0), f=(-1,2,2)/3 in that metric. The child-to-parent map fixes e and sends f to 4e+f. The ordered orthogonal probes are qe+pf and −pe+qf, with signed coordinates. Their image coordinates are (q+4p,p) and (4q−p,q). https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395754782 https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395816004

**Definition 1.1 (Squared height of an integer address).**

$$\forall p,q \in \mathbb{Z}, \operatorname{H}\left(p, q\right) = p^{2} + q^{2}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.height` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A nonzero address gives two linearly independent images. The image determinant in the specified ordered basis equals this height.

**Definition 1.2 (Squared dot-product numerator).**

$$\forall p,q \in \mathbb{Z}, \operatorname{N}\left(p, q\right) = 16 \cdot \operatorname{A}\left(p, q\right)^{2}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.overlapNum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here A(p,q)=q²+4pq−p². The image dot product is 4A(p,q).

**Definition 1.3 (Squared norm-product denominator).**

$$\forall p,q \in \mathbb{Z}, \operatorname{D}\left(p, q\right) = \operatorname{H}\left(p, q\right)^{2} + \operatorname{N}\left(p, q\right)$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.overlapDen` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two-dimensional Gram identity expresses the product of the squared image norms as the sum of the squared dot product and the squared determinant. The rational quotient K(p,q)=N(p,q)/D(p,q) is the squared normalized ray overlap for every nonzero address. The homogeneous image rays have rational representatives. Unit representatives use positive real square roots of their squared norms, and the signed normalized inner product is 4A(p,q)/√D(p,q). Its sign depends on the chosen orientations. Rationality here applies to K and the homogeneous coordinates. The same physical angle is preserved when the child metric is transported to the parent by the inverse map. The height budget uses primitive integer coordinates on this rational plane. A physical clock interpretation requires a separate law. https://github.com/the-omega-institute/trureturing-requests/issues/1396

**Definition 1.4 (Consecutive Fibonacci heights).**

$$\forall n \in \mathbb{N}, h_{n} = \left(F_{n}\right)^{2} + \left(F_{n + 1}\right)^{2}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.fibHeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Fibonacci numbers begin at F₀=0 and F₁=1. The coordinate step sends (p,q) to (q,p+q).

**Theorem 1.5 (Sharp primitive attainment for every positive integer budget).**

$$\begin{aligned}\forall B \in \mathbb{N}, 0 < B \implies \exists n \in \mathbb{N},\\h_{n} \le B < h_{n + 1} \land 0 < h \land (\forall d \in \mathbb{N}, d \mid F_{n} \implies d \mid F_{n + 1} \implies d = 1) \land\\(\forall p,q \in \mathbb{Z}, (p \neq 0 \lor q \neq 0) \implies \operatorname{H}\left(p, q\right) \le B \implies\\0 < \operatorname{D}\left(p, q\right) \land \operatorname{N}\left(p, q\right) \cdot \left(81 \cdot h^{2} - 64\right) \le \left(80 \cdot h^{2} - 64\right) \cdot \operatorname{D}\left(p, q\right)) \land\\\operatorname{N}\left(F_{n}, F_{n + 1}\right) = 80 \cdot h^{2} - 64 \land \operatorname{D}\left(F_{n}, F_{n + 1}\right) = 81 \cdot h^{2} - 64 \land\\\operatorname{N}\left(F_{n}, F_{n + 1}\right) \cdot \left(81 \cdot h^{2} - 64\right) = \left(80 \cdot h^{2} - 64\right) \cdot \operatorname{D}\left(F_{n}, F_{n + 1}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.every_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout the formula h=hₙ and the integer comparisons use the natural numbers by their canonical casts where required. The heights increase strictly, so h is the largest Fibonacci height within B. It is positive, so 81h²−64 is positive. The attaining pair has height h and gcd 1. Dividing the integer comparison by the positive denominators gives the maximum below over relatively prime integer pairs of positive height at most B in the stated plane. The same upper bound holds before imposing coprimality.

$$
\begin{aligned}\forall B \in \mathbb{N}, 0 < B \implies \operatorname{Kmax}\left(B\right) = \frac{80 \cdot h^{2} - 64}{81 \cdot h^{2} - 64}\\= \frac{80}{81} - \frac{64}{81 \cdot \left(81 \cdot h^{2} - 64\right)}\end{aligned}
$$

Write d=p²+pq−q². Signed descent excludes d=0 on nonzero addresses. Reduction modulo five gives |d|=1 or |d|≥4. In the first case sign change and quarter-turn reduce to the nonnegative unit solutions, whose reverse Fibonacci step descends to (0,1). Consecutive heights satisfy hₙ₊₁<3hₙ, so the second case also gives H(p,q)≤hₙ|d| under the cap. The difference of the integer cross products is 64((hₙd)²−H(p,q)²). It vanishes at the consecutive Fibonacci pair, where |d|=1. https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395902037 https://github.com/the-omega-institute/trureturing-requests/issues/1396#issuecomment-7396028566

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.every_budget`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.fibHeight`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.height`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.overlapDen`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.overlapNum`
