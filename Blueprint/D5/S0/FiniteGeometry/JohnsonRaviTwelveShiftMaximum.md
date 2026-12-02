# Johnson–Ravi's twelve-shift maximum

## Abstract

The sharp ordered additive triple count for twelve shifts at every residue.

**Theorem 1.1 (The greatest attainable twelve-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 12 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 12(t - r) + r^2 - 15\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum.result_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For natural n at least four and natural t below 3^n, CountTriples(A,B) counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The shift set A has twelve elements and B has t. Write r for t modulo twenty-seven, with all subtractions taken in the natural numbers. The bound and the attaining construction also cover t = 0 and r = 0.

For fixed B, select five opposite pairs in decreasing order of overlap, starting with the zero shift. Each representative maximizes the score among original shifts still unselected. The sixth representative gives a threshold for comparing any twelve original shifts to the selected eleven together with that last representative.

If the first four directions span a cube and the fifth is transverse, the last score is at most the fifth score. On each of three horizontal cube slices, the first nine shifts lose at least the larger of the nine-shift deficit and the deficit for three independent directions, counting both signs of each direction. Three times the fifth shift's deficit contributes at least three times the spread of the occupancies. A finite occupancy inequality gives a subadditive residue profile that meets the target outside residues 2, 3, 24 and 25.

At those four residues, the first eleven selected shifts have at least the known eleven-shift deficit. The sixth directional deficit is at least that deficit divided by ten and rounded up. If the first four directions are independent, twice their combined directional deficit and three copies of their rounded-up average give the required bound.

If the first five directions span a cube, the final representative is either in that cube span or transverse to it. Within the span, each of the fifteen omitted shifts removes at least the common overlap lower bound. In the transverse case, use the eleven-shift deficit on each of three cube slices and add the spread of their occupancies. Subadditivity combines the local residue bounds across affine fibers.

For attainment, add the sum of the first and third coordinate shifts to the eleven-shift cube construction. Fill whole cube cosets and one residual cube in plane-slice order. The residual score is checked at every residue modulo twenty-seven.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum.result_twelve`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum](JohnsonRaviElevenShiftMaximum.md)
