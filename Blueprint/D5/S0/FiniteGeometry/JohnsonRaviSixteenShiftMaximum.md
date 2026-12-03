# Johnson–Ravi's sixteen-shift maximum

## Abstract

The sharp ordered additive triple count for sixteen shifts at every residue.

**Theorem 1.1 (The greatest attainable sixteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 16 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 16(t - r) + r^2 - 11\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.result_sixteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has sixteen shifts and B has t points. Write r for t modulo 27. Subtraction in the formula is in the natural numbers. Problem 7.1 takes positive t and nonzero r. The formula gives 16t at residue zero.

For fixed B, a shift scores the number of points it sends back into B. Its deficit is t minus that score. Zero has score t and opposite shifts have equal scores. Greedy selection gives zero, seven opposite pairs and an eighth direction used once. The eighth score bounds every remaining score. The target deficit from 16t exceeds the fifteen-shift deficit by min(d,9), where d = min(r,27-r). If the eighth deficit is at least min(d,9), the fifteen-shift bound pays for the prefix and the eighth shift pays the difference.

In the other case all selected directions have deficit less than d. If there are four independent directions, the small-distance bound forces d at least five. Let Q be the four-direction deficit bound increased by one at distances five and six. In those two cases each direction loses at most d-1. The cap passes to every affine fiber of the four directions. Complementing in an 81-point fiber preserves directional deficits, so at most 40 occupied points suffice. The ordinary slice estimates leave equality cases with sorted occupancies (0,2,3), (1,1,3), (1,2,2) at distance five and (0,3,3), (2,2,2) at distance six. Attaining the slice bounds in these cases forces a coordinate direction above the cap. Subadditivity modulo 27 combines the strengthened bounds across fibers.

If the fourth direction first reaches rank four, the seven remaining shift scores cost at least the ceiling of Q/4 apiece, for a total deficit of at least 2Q + 7 ceil(Q/4). If the fifth direction first reaches rank four, reorder the four preceding pairs inside their cube. The basis bound and the score order give at least 2Q + 3 ceil(Q/4) + 2 ceil(Q/2). Both bounds meet the target for d at least five.

If the sixth, seventh or eighth direction first leaves the cube, the horizontal counts are eleven, thirteen and fifteen, and the transverse weights are five, three and one. In each four-dimensional fiber the transverse deficit is at least the spread of the three cube occupancies. For the sixth direction the horizontal deficit is at most 40 when d = 5 and at most 50 when d = 6, since each of the ten nonzero horizontal shifts has deficit at most d-1. Each fiber inherits that cap. The sixth-direction profile sets the entries at distances two, three and four to 25, 30 and 43. The cap-50 profile also sets distance five to 51, and the unrestricted profile also sets distance six to 54. The seventh-direction profile sets distances two and three to 27 and 36. The eighth-direction profile is the target itself. Slice inequalities and cyclic subadditivity give the target in each applicable distance range.

If the shifts stay in a cube, each of the eleven omitted shifts costs at least max(0,m-9,2m-27) in a cube with m occupied points. Sum the resulting cyclically subadditive deficit over the affine cubes. For attainment take the first sixteen shifts in base-three cube order. Fill whole cube cosets and take the first r points of one more cube in the same order. The finite calculation gives the attaining count for all 27 residual segment sizes.

**Theorem 1.2 (Translation preserves directional overlap).**

$$\forall S: \operatorname{Finset}\left(Cube\right), \forall t, a: Cube, \operatorname{Overlap}\left(\operatorname{Translate}\left(S, t\right), a\right) = \operatorname{Overlap}\left(S, a\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.shiftCount_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cube is the third power of the ternary field. For any finite subset S of the cube and any cube vectors t and a, translating every point of S by t preserves its overlap count in direction a. A point p and its neighbor p+a belong to S exactly when p+t and (p+t)+a belong to the translated set.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.result_sixteen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.shiftCount_translate`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum](JohnsonRaviFifteenShiftMaximum.md)
