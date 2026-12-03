# Johnson–Ravi's fifteen-shift maximum

## Abstract

The sharp ordered additive triple count for fifteen shifts at every residue.

**Theorem 1.1 (The greatest attainable fifteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 15 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 15(t - r) + r^2 - 12\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum.result_fifteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For natural n at least four and natural t below 3^n, CountTriples(A,B) counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The shift set A has fifteen elements and B has t. Write r for t modulo twenty-seven, with all subtractions taken in the natural numbers. Problem 7.1 asks for this value at positive t and nonzero r. The theorem also gives the maximum at residue zero, including t = 0.

For fixed B, the overlap of a shift counts the elements of B that it sends back into B. Opposite shifts have equal overlap. Select zero and seven opposite pairs by greedy overlap. The threshold at the seventh pair bounds the score of every fifteen-element shift set.

Write d for the cyclic distance of r from zero and D for the deficit of the asserted maximum from 15t. The deficit of a single shift is t minus its overlap. If the selected shifts reach rank four by the sixth pair and d is at most four, discard one sign of the seventh pair and apply the fourteen-shift theorem. The discarded sign has deficit at least d by the four-independent-direction small-distance bound, and D exceeds the fourteen-shift deficit by d.

At distances at least five, let Q be the lower bound on the sum of deficits in four independent directions. If the fourth pair reaches rank four, the next three directions each cost at least the ceiling of Q divided by four. This gives a total deficit of at least twice Q plus six times that ceiling. If the fifth pair reaches rank four, reorder the four earlier pairs by overlap inside their cube. Write E for the sum of their directional deficits, e for the third deficit in this order and f for the fifth deficit. The proof gives E + f at least Q + e, e + f at least the ceiling of Q divided by two, and 4f at least Q. The resulting lower bound on 2E + 6f is twice Q plus twice each ceiling. Both bounds meet D at every distance at least five.

If all shifts lie in a cube, the omitted-shifts estimate supplies D on each affine cube. If the sixth or seventh direction leaves the cube of its predecessors, use the eleven- or thirteen-shift deficit in each of the three cube slices of a four-dimensional fiber. Each transverse score costs at least the difference between the largest and smallest slice occupancies. Charge four scores at the sixth pair, using the greedy ordering to bound the seventh pair, or two scores when only the seventh pair is transverse. Checking all occupancy triples gives D for the seventh pair. For the sixth pair it gives a reduced profile with values 24, 30 and 42 at cyclic distances 2, 3 and 4. Each profile is cyclically subadditive, so the fiber bounds sum to the bound at the global residue. The reduced profile agrees with D at distances at least five.

For attainment, add both signs of the first-plus-third and second-plus-third coordinate shifts to the eleven-shift cube set. Take whole cube cosets and the initial segment of one residual cube in plane-slice order. Checking the 27 segment sizes verifies the attaining count before lifting the construction to the ambient space.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum.result_fifteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum](JohnsonRaviFourteenShiftMaximum.md)
