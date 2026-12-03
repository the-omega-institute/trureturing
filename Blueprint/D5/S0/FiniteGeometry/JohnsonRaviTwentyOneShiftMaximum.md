# Johnson–Ravi's twenty-one-shift maximum

## Abstract

The sharp ordered additive triple count for twenty-one shifts at every residue.

**Theorem 1.1 (The upper bound on one cube).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.cube_upper`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.cube_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For finite subsets D and C of the three-dimensional ternary cube with D of size 21, the ordered additive triple count for D and C plus the twenty-one-shift deficit at the residue of the size of C modulo 27 is at most 21 times the size of C. The bound uses the six omitted cube shifts.

**Theorem 1.2 (The greatest attainable twenty-one-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 21 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 21(t - r) + r^2 - 6\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has twenty-one shifts and B has t points. Write r for t modulo 27 and use truncated subtraction. The published case has positive t and nonzero r. At residue zero the formula gives 21t.

For fixed B, choose zero, ten opposite pairs in descending order of overlap with B. Deleting any selected shift gives a twenty-shift instance. In a strict counterexample this bounds each directional loss by min(r,27-r,9) minus two.

In rank three, the six omitted cube shifts bound the score. Cyclic subadditivity combines the losses across cosets. For a first transverse step after a nineteen-shift prefix, the corresponding deficit and spread bounds directly exclude a strict violation. For prefix sizes seven, nine, eleven, thirteen, fifteen and seventeen, the occupancy certificate forces one partial four-dimensional fiber. Every selected shift must preserve it. Bounds on horizontal pair mass and matches between slices exclude the remaining occupancy patterns.

For attainment, use the first twenty-one cube shifts in base-three order. Each full cube coset contributes twenty-one times its occupancy. The first r points of a further coset attain the residual contribution.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.cube_upper`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry](JohnsonRaviTwentyOneLocalGeometry.md)
