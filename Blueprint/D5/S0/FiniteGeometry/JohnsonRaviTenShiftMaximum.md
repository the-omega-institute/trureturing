# Johnson–Ravi's ten-shift maximum

## Abstract

The sharp ordered additive triple count for ten shifts at every residue.

**Theorem 1.1 (The greatest attainable ten-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 10 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 10(t - r) + r^2 - 17\operatorname{max}\left(0, r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least four and natural t < 3^n, the theorem gives the maximum ordered triple count with ten shifts. It includes t = 0 and t divisible by twenty-seven. CountTriples counts the ordered triples (a,b,b') in A times B times B with a+b=b'.

Choose zero, four opposite pairs in decreasing order of overlap, and a last shift outside those pairs. If E is the sum of the four paired directional deficits and f is the deficit of the last shift, the selected score is 10t − 2E − f and bounds the original score.

The nine-shift theorem bounds 2E below by the residue deficit modulo nine. Together with the greedy order, any strict exceedance would force the triples formed by the first two directions and either of the next two to fall below the independent-direction cube profile. The four pairs and zero therefore fill the plane spanned by the first two directions. The final shift is transverse to that plane.

Within each affine cube, the nine horizontal shifts contribute the sum of the three slice occupancies squared. The transverse shift contributes at most the sum of the three pairwise minima. The finite occupancy inequality and cyclic subadditivity give the global bound.

For attainment, use the nine plane shifts and one transverse shift. Fill whole cube cosets and a residual cube in slice order, taking an initial segment in the last slice. The residual counts attain the formula for each of the twenty-seven residues.

**Theorem 1.2 (Residues four and twenty-three).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land 0 < t \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \land (r = 4 \lor r = 23) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 10 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 10 t - 24\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

At residues four and twenty-three the exact formula simplifies to 10t − 24.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten_all`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum](JohnsonRaviNineShiftMaximum.md)
