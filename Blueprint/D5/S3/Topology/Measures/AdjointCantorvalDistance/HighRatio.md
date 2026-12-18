# Trivial distance center of a high-ratio geometric adjoint

## Abstract

Uniform exclusion of positive center distances at high geometric ratios.

The normalized adjoint fills the odd-order gaps of the geometric Cantor set in [0,1]. The even-order open gaps are precisely the missing points of the hull. A distance d belongs to C(A) when d ≥ 0 and every x in A has a point of A at distance d.

Theorem 8.1 of Jastrzębski and Marchwicki excludes b=q−q² for all 1/3<q<1/2. In the high-ratio range it uses the same translated central interval I+b, where I=(q,2b), and bounds the lengths of filled components. The proof here exhibits a reflected even gap in I+b. https://arxiv.org/html/2612.09143v1#S8.Thmtheorem1

Theorem 8.7(a) gives the full center {0} on [0.47,0.474]. Problem 10.1 asks about 0.474<q<1/2 and reports three chains of 24, 42 and 9 triples giving the full center on (0.474,0.485]. The proof here uses the affine geometry of §2.2, the two-neighbor exclusion of Lemma 3.2 and the scaling of Lemma 3.8 in a uniform translated-gap argument on [47/100,1/2). https://arxiv.org/html/2612.09143v1#S8.Thmtheorem7 https://arxiv.org/html/2612.09143v1#S10.Thmtheorem1

Prior checks report companion coverage beyond 0.485 and pointwise rational chains including q=49/100. The full extent of companion overlap and publication priority remain unverified. https://cantorvals.piojas.pl/results/problem-10-1/

**Theorem 1.1 (Normalized adjoint).**

$$\forall q: \operatorname{Real}\left(\right), \frac{47}{100} \leq q \Rightarrow q < \frac{1}{2} \Rightarrow \operatorname{distanceCenter}\left(\operatorname{adjoint}\left(q\right)\right) = \{0\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio.normalized_center_eq_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

Put r=q², b=q−r, e=1−2q, D=(1−r)/2 and E=q−q³. For an even gap G whose translate G−d lies in (0,d), any x in the translated interval and in A has x−d<0 and x+d in G. If the translate misses A, its midpoint lies in an even gap and the surviving endpoints of that gap force containment. The containing gap has at least the translated length, and equal lengths force alignment.

For r/2<d≤b/2, intersect the filled interval [q³,r−q³] with (r−d,b−d) and (0,d). For b/2<d≤r, translate the left order-two gap and compare it with the two longest gaps. For r<d<b, use zero.

At d=b, choose the first odd power P from q³,q⁵,… with P<e. The inequalities e<q³ and e²<qP put the even gap (1−b−(1−q)P,1−b−qP) inside (q+b,3b). Its midpoint minus b lies in (q,2b), with its left neighbor in the left order-two gap.

For b<d≤D, translate (q−q³+q⁴,q−q⁴). Inside (0,r), only the two order-four gaps can contain a translate of its length, and their alignments occur at b and E. At E, use the reflected gap (1−b−q³+q⁴,1−b−q⁴). Its translate has offset (1−q)² from (q⁴,q³−q⁴) in (b,q). That offset lies strictly between b and b+(1−q)r, so neither order-four gap there aligns.

For D≤d≤1/2, the right order-two gap gives a translate that misses both order-two gaps. Scaling the witnesses by rʲ covers all 0<d≤1/2, because the bands are (rʲ⁺¹/2,rʲ/2]. Above one half use the midpoint 1/2. Distance zero is realized by taking the same point.

**Theorem 1.2 (Literal adjoint of the one-based geometric achievement set).**

$$\forall q: \operatorname{Real}\left(\right), \frac{47}{100} \leq q \Rightarrow q < \frac{1}{2} \Rightarrow \operatorname{distanceCenter}\left(\operatorname{literalAdjoint}\left(q\right)\right) = \{0\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio.literal_center_eq_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Acknowledgement.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Commentary.*

Multiplication by the positive factor q/(1−q) sends the normalized digit sequence (1−q)qⁿ⁻¹ for n≥1 to qⁿ and preserves gap order. The frozen literal adjoint bridge applies to the actual subseries sums of qⁿ, indexed from one. Fact 2.1 scales the entire distance center by the same factor, so the singleton {0} is the literal center. This covers the high-ratio tail of survey Problem 35. https://arxiv.org/html/2512.17285v1#Thmproblem35

## References

- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio.literal_center_eq_singleton`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio.normalized_center_eq_singleton`
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance](../AdjointCantorvalDistance.md)
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/Classification](Classification.md)
