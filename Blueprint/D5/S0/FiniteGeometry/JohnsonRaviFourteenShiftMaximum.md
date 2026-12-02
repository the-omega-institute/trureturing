# Johnson–Ravi's fourteen-shift maximum

## Abstract

The sharp ordered additive triple count for fourteen shifts at every residue.

**Theorem 1.1 (The greatest attainable fourteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 14 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 14(t - r) + r^2 - 13\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum.result_fourteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For natural n at least four and natural t below 3^n, CountTriples(A,B) counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The shift set A has fourteen elements and B has t. Write r for t modulo twenty-seven, with all subtractions taken in the natural numbers. Problem 7.1 asks for this value at positive t and nonzero r. The theorem also gives the maximum at residue zero, including t = 0.

For fixed B, the overlap of a shift counts the elements of B that it sends back into B. Opposite shifts have equal overlap. Choose zero, six opposite pairs and one further shift by greedy overlap. The resulting fourteen shifts have at least the original score.

The deficit of a direction is the cardinality of B minus its overlap. When the selected shifts span at least four dimensions and the residue is at cyclic distance at most four from zero, the thirteen-shift theorem bounds the first thirteen scores. The last shift has deficit at least that cyclic distance. At distance four, this uses a local bound on four independent directions. The displacements between four points span at most three dimensions, so one coordinate direction has zero overlap. The complement identity transfers the deficit to a seventy-seven-point subset of the same four-dimensional fiber.

At cyclic distances of at least five, when the fourth or fifth pair first brings the span to rank four, the four-direction deficit bound and the greedy ordering of the overlaps give a lower bound on the total deficit, and a finite comparison at each such residue modulo twenty-seven shows that this meets the required deficit. If the first five pairs span a cube, a sixth transverse pair gives an eleven-shift slice bound plus three transverse scores. If only the last shift is transverse, the corresponding weights are thirteen and one. The occupancy inequalities combine across fibers by subadditivity. If all shifts lie in the cube, the omitted-shifts bound applies.

For attainment, add the sum of the second and third coordinate shifts to the thirteen-shift cube construction. Take whole cube cosets and the initial segment of one residual cube in plane-slice order. This segment has the required score at every residue.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum.result_fourteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum](JohnsonRaviThirteenShiftMaximum.md)
