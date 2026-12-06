# Seven coupons in three triple draws

## Abstract

The maximum probability of collecting all seven coupons in three independent triple draws is one third, with equality exactly for the star laws.

**Theorem 1.1 (Three-draw maximum and attainment).**

$$\exists x \in \Delta,\; P(x) = \frac{1}{3} \land (\forall y \in \Delta,\; P(y) \le P(x))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_three_draw_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* N. I. Zderzhikov and D. A. Shabanov (2026). *Extremal distributions for (a : b)-cuts in hypergraphs and the coupon collector's problem with group drawings*. DOI: [10.48550/arXiv.2611.38970](https://doi.org/10.48550/arXiv.2611.38970). URL: <https://arxiv.org/abs/2611.38970v1>.

*Commentary.*

This settles the optimal value and exhibits an attaining law for the k = 3 case of Section 8 for (a, b) = (7, 4), with seven coupons and three coupons drawn each time. The simplex consists of all nonnegative real weights on the 35 triples with total mass one. P sums the products of the three weights over all ordered draws whose union is the entire coupon set.

A maximizer of smallest support has a supported completion for every pair of supported triples. Two-sided variation excludes rectangles in this support. The stationary equations force a disjoint pair, which can be moved to the fixed pair by a coupon permutation. The checked search covers every such support and supplies its relabeling to one of nine covering types.

The certificate tensor evaluates to one minus three times P on the simplex. The star type has an analytic sum-of-squares bound. For each of the other eight types, cone subdivision covers the nonnegative orthant. Every leaf has nonnegative integer coefficients and strictly positive diagonal coefficients.

An attaining law puts mass one third on a fixed triple and mass one sixth on each of the four triples of its complement. There are six choices of a pair of distinct complement triples and six orderings per choice.

**Theorem 1.2 (All maximizing laws).**

$$\forall x \in \Delta,\; P(x) = \frac{1}{3} \Leftrightarrow (\exists A \in T,\; \operatorname{StarLaw}(x,A))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_probability_eq_third_iff_starLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* N. I. Zderzhikov and D. A. Shabanov (2026). *Extremal distributions for (a : b)-cuts in hypergraphs and the coupon collector's problem with group drawings*. DOI: [10.48550/arXiv.2611.38970](https://doi.org/10.48550/arXiv.2611.38970). URL: <https://arxiv.org/abs/2611.38970v1>.

*Commentary.*

T is the set of the 35 triples. StarLaw(x,A) means that x assigns one third to A, one sixth to each triple disjoint from A, and zero to every other triple. Each of the 35 choices of A gives a distinct law.

At equality, strict positivity rules out the eight non-star types. In the star type, the vanishing squares force the four leaf weights to coincide and the center to carry half their total mass.

For an arbitrary maximizer, an uncovered supported pair permits an objective-preserving transfer that removes one of the two triples. Induction on support size reduces to the pair-complete case. A directional gap at the star excludes a last transfer into it.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_probability_eq_third_iff_starLaw`
- Truth anchor: `D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_three_draw_maximum`
