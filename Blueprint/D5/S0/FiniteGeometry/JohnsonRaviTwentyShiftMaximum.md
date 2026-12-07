# Johnson–Ravi's twenty-shift maximum

## Abstract

The sharp ordered additive triple count for twenty shifts at every residue.

**Theorem 1.1 (The greatest attainable twenty-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 20 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 20(t - r) + r^2 - 7\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has twenty shifts and B has t points. Write r for t modulo 27 and use truncated subtraction. The published case has positive t and nonzero r. At residue zero the formula gives 20t.

For fixed B, choose zero, nine opposite pairs and a last shift in descending order of overlap with B. Deleting any selected shift gives a nineteen-shift instance. In a strict counterexample this bounds each directional loss by min(r,27-r,9) minus one.

In rank three, the seven omitted cube shifts bound the score. Cyclic subadditivity combines the losses across cosets. For a first transverse step after a nineteen-shift prefix, the corresponding deficit and spread bounds directly exclude a strict violation. For prefix sizes seven, nine, eleven, thirteen, fifteen and seventeen, the occupancy certificate forces one partial four-dimensional fiber. Every selected shift must preserve it. Bounds on horizontal pair mass and matches between slices exclude the remaining occupancy patterns.

For attainment, use the first twenty cube shifts in base-three order. Each full cube coset contributes twenty times its occupancy. The first r points of a further coset attain the residual contribution.

**Theorem 1.2 (Nineteen-prefix deficit in a four-dimensional fiber).**

$$\forall D: \operatorname{Finset}\left(Cube\right), \forall C: \operatorname{Finset}\left(Cube \times F\right), \operatorname{card}\left(D\right) = 19 \implies \operatorname{LastLocal}\left(\operatorname{SliceOccupancy}\left(C, 0\right), \operatorname{SliceOccupancy}\left(C, 1\right), \operatorname{SliceOccupancy}\left(C, 2\right)\right) \leq 19 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(\operatorname{CubeHorizontal}\left(D\right), C\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.last_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

SliceOccupancy is the cardinality of a cube slice as a finite index below twenty-eight. CubeHorizontal embeds the shift set with zero final coordinate.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.last_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum](JohnsonRaviNineteenShiftMaximum.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction](JohnsonRaviTwentyFiberReduction.md)
