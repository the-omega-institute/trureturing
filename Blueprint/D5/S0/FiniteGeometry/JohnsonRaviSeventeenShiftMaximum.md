# Johnson–Ravi's seventeen-shift maximum

## Abstract

The sharp ordered additive triple count for seventeen shifts at every residue.

**Theorem 1.1 (The greatest attainable seventeen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 17 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 17(t - r) + r^2 - 10\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has seventeen shifts and B has t points. Write r for t modulo 27. Subtraction in the formula is in the natural numbers. Problem 7.1 takes positive t and nonzero r. The formula gives 17t at residue zero.

For fixed B, a shift scores the number of points it sends back into B. Zero scores t and opposite shifts have equal scores, so a maximizing set contains zero and eight greedily chosen opposite pairs. Delete one sign of the last pair and apply the sixteen-shift bound. The target deficits differ by min(d,9) for d = min(r,27-r). The total deficit of the eight pairs and the seventeen-shift target are both even. Thus any strict counterexample has last-pair directional deficit at most min(d,9) minus two.

If the selected shifts stay in a three-dimensional span, the ten omitted shifts supply the cube bound. Cyclic subadditivity sums the deficit across affine cubes. Otherwise take the first shift outside the span of the preceding shifts, once that span has rank three. The preceding horizontal set has size s in {7,9,11,13,15}. Its score dominates all remaining scores up to the bound given by the first transverse shift. For s = 9 and d at least seven, the weighted fifth-direction bound already reaches the target.

Write q for the transverse deficit. In each affine fiber of the four directions, the three cube occupancies determine a horizontal lower bound and a spread. The total horizontal deficit is at most (s-1)q and the sum of the spreads is at most q. The joint bound in JohnsonRaviSeventeenCertificate forces s = 7, d = 6, q = 4, total horizontal deficit 24, total spread 3 and a fiber with occupancy multiset {0,3,3} or {24,24,27}. These multisets are exchanged by complementing in the 81-point fiber, which preserves the directional deficits.

For occupancy {0,3,3}, a total horizontal deficit at most 24 forces both three-point slices to attain their individual score bounds. A saturated slice has overlap in at most one coordinate direction, as follows by translating one of its points to zero and checking the two remaining points. Each of the three independent directions must have positive overlap in at least one slice because each loses at most four of the six points. Two slices cannot cover three directions. Hence this fiber alone exceeds the total horizontal cap.

For attainment take the first seventeen shifts in base-three cube order. Fill whole cube cosets and take the first r points of one further cube in that order. The residual segment attains the stated count at every residue modulo 27.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate](JohnsonRaviSeventeenCertificate.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum](JohnsonRaviSixteenShiftMaximum.md)
