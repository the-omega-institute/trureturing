# Johnson–Ravi's eleven-shift maximum

## Abstract

The sharp ordered additive triple count for eleven shifts at every residue.

**Theorem 1.1 (The greatest attainable eleven-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 11 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 11(t - r) + r^2 - 16\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.result_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For natural n at least four and natural t below 3^n, maximize the number of ordered triples (a,b,b') in A times B times B with a+b=b', where A has eleven elements and B has t. Write r for t modulo twenty-seven. The displayed subtractions are natural-number subtractions. The result also includes t = 0 and t divisible by twenty-seven.

For fixed B, bound the score by choosing zero and five opposite pairs, each time maximizing the overlap among the original shifts outside the pairs already chosen. A shift and its negative have the same score. The fifth overlap bounds every unchosen score and is at most each of the first four overlaps.

When all five directions lie in a three-dimensional span, the sum of all twenty-seven shift scores in a cube of occupancy m is m squared. This includes the case where the first four pairs fill a plane, since the fifth direction then extends that plane to a cube. Each of the sixteen omitted shifts costs at least max(m−9, 2m−27). This follows by counting the union of two and of three translates of the occupied sites, whose pairwise intersections have equal size.

When the first four pairs span three dimensions and the fifth direction is transverse, use the nine-shift bound in each parallel cube slice. The transverse pair loses at least twice the difference between the largest and smallest slice occupancies. A finite inequality for the three occupancies gives the eleven-shift deficit on that coset.

When the first four directions are independent, the three independent directions in each cube slice provide their deficit profile. The fourth direction loses at least the spread of the slice occupancies. The resulting four-direction profile and the eleven-shift deficit are subadditive modulo twenty-seven, so their respective local bounds sum over cosets. The fifth directional deficit is at least the rounded-up average of the first four, which gives the required total deficit in the independent case.

For attainment, take all nine plane shifts and both opposite shifts in a transverse direction. Fill whole cube cosets and use an initial segment in one residual cube, filling its plane slices in order. The residual score attains the displayed formula for every residue.

**Theorem 1.2 (The overlap lower bound for a finite ternary space).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.omittedOverlapMin_le_shiftCount`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.omittedOverlapMin_le_shiftCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a ternary space of size q, a set of size m meets each translate in at least max(m−q/3, 2m−q) sites. The union of two translates gives the second bound. The union of three translates with equal pairwise overlaps gives the first.

**Theorem 1.3 (Subtracting the overlap contributed by omitted shifts).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.shiftTripleCount_add_omittedOverlapMin_le`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.shiftTripleCount_add_omittedOverlapMin_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of all overlaps is m². Every omitted shift contributes at least the common overlap lower bound. In a cube, substitute q=27 to recover the bound used by the eleven-shift theorem.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.omittedOverlapMin_le_shiftCount`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.result_eleven`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.shiftTripleCount_add_omittedOverlapMin_le`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum](JohnsonRaviTenShiftMaximum.md)
