# Johnson–Ravi's ten-shift maximum at two residues

## Abstract

The sharp ordered additive triple count for ten shifts at residues four and twenty-three.

**Theorem 1.1 (The greatest attainable ten-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, 4 \leq n \land 0 < t < 3^n \land (\operatorname{mod}\left(t, 27\right) = 4 \lor \operatorname{mod}\left(t, 27\right) = 23) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 10 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 10 t - 24\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least four and natural t with 0 < t < 3^n and t modulo twenty-seven equal to four or twenty-three, the maximum is 10t − 24. CountTriples counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The greatest-element assertion includes attainment and the upper bound for every admissible pair.

Greedy score selection bounds the original count by zero, four opposite pairs, and a fifth signed direction. Each directional deficit is t minus its translation overlap. Deleting the final shift gives nine shifts with deficit at least twenty, by the sharp nine-shift bound at residues four and five modulo nine. If the ten-shift deficit were at most twenty-three, the first two directional deficits would sum to four and the last three would each equal three.

For independent directions, the ternary cube bound follows from the two-direction plane profile and the overlaps of consecutive slices. Residue subadditivity combines the cube deficits across cosets. At the two target residues the three directional deficits sum to at least eight. Each triple through the first two greedy directions would have deficit seven, so all ten shifts would lie in their nine-point plane.

Use all nine shifts of a plane and one transverse shift in a cube. Fill whole cube cosets and a single partial coset, with four points in the plane or their cube complement. Full cosets contribute ten times their occupancy and the partial coset loses twenty-four. The other residues are outside the scope of this theorem.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum](JohnsonRaviNineShiftMaximum.md)
