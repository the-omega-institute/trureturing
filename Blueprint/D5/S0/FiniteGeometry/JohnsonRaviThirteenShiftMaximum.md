# Johnson–Ravi's thirteen-shift maximum

## Abstract

The sharp ordered additive triple count for thirteen shifts at every residue.

**Theorem 1.1 (The greatest attainable thirteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 13 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 13(t - r) + r^2 - 14\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum.result_thirteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For natural n at least four and natural t below 3^n, CountTriples(A,B) counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The shift set A has thirteen elements and B has t. Write r for t modulo twenty-seven, with all subtractions taken in the natural numbers. The bound and the attaining construction also cover t = 0 and r = 0.

For fixed B, the overlap of a shift is the number of elements of B that it sends back into B. Opposite shifts have equal overlap. Starting with zero, select six opposite pairs by taking a highest-overlap original shift outside the pairs already selected. Comparing all original scores at the sixth representative's overlap shows that the thirteen selected shifts have at least the original score.

The deficit of a direction is the number of elements of B minus its overlap. If the first four directions are independent, the four-direction bound controls their total deficit. Each later direction contributes at least the rounded-up average of those four deficits.

If the first four pairs span a cube and the fifth direction is transverse, choose the first four representatives in decreasing overlap from their symmetric set. Their first two directions and one of the next two span the cube. The four-direction bound controls their deficits together with the fifth deficit, while the nine-shift bound controls the sum over the four cube pairs. These two lower bounds and the ordering of the deficits give the required residue bound.

If the first five pairs span a cube, a sixth pair within the span leaves fourteen omitted cube shifts, each with a common lower bound on overlap. A transverse sixth pair loses twice the spread of three cube-slice occupancies in addition to the eleven-shift deficit on each slice. The occupancy inequality gives the thirteen-shift deficit locally, and subadditivity combines it across affine fibers.

For attainment, add both signs of the sum of the first and third coordinate shifts to the eleven-shift cube construction. Fill whole cube cosets and one residual cube in plane-slice order. The initial segment in the residual cube gives the required score at each residue.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum.result_thirteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum](JohnsonRaviElevenShiftMaximum.md)
