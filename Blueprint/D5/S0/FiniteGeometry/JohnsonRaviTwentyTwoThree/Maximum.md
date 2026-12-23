# Johnson–Ravi's twenty-two- and twenty-three-shift maxima

## Abstract

The attained maxima for twenty-two and twenty-three shifts at every residue.

**Theorem 1.1 (Twenty-two shifts).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 22 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 22(t - r) + r^2 - 5\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentytwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every natural n at least four and natural t below 3^n, take finite subsets A and B of the ternary vector space with the displayed sizes. CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. Write r for t modulo 27 and use truncated subtraction. IsGreatest includes an attaining pair of sets and an upper bound for every admissible pair. The published range has positive t and nonzero r. At residue zero the maximum is the shift count times t, including t = 0.

For fixed B, zero is a largest overlap and the nonzero overlaps come in equal opposite pairs. The sum of the twenty-two largest overlaps is the mean of the corresponding sums for twenty-one and twenty-three shifts. The proposed values have the same midpoint relation, so the two odd-shift bounds give the upper bound.

For attainment, take the indicated number of initial cube shifts in base-three order. Fill complete cube cosets and use the first r points of one further coset. For s shifts, each complete coset contributes 27s and the partial coset contributes r² − (27 − s)c, where c = max(0, r − 9, 2r − 27).

**Theorem 1.2 (Twenty-three shifts).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 23 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 23(t - r) + r^2 - 4\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every natural n at least four and natural t below 3^n, take finite subsets A and B of the ternary vector space with the displayed sizes. CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. Write r for t modulo 27 and use truncated subtraction. IsGreatest includes an attaining pair of sets and an upper bound for every admissible pair. The published range has positive t and nonzero r. At residue zero the maximum is the shift count times t, including t = 0.

A greedy set uses zero and eleven opposite pairs. Deleting a pair applies the twenty-one-shift maximum and bounds each directional loss in a strict violation. The rank-three bound uses the four omitted cube shifts. Once a pair leaves the cube, the horizontal-prefix and transverse loss inequalities constrain the occupancies of actual fibers. At cyclic distance at most nine, first pass to the complement when the original residue is at least 14. Discarding full 81-point fibers then reduces the bound to the square of the normalized residue. At larger distances, the unique partial fiber is handled by the normalized slice profiles, nested-slice bounds, and simultaneous axial bounds from coordinate compression.

For attainment, take the indicated number of initial cube shifts in base-three order. Fill complete cube cosets and use the first r points of one further coset. For s shifts, each complete coset contributes 27s and the partial coset contributes r² − (27 − s)c, where c = max(0, r − 9, 2r − 27).

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentytwo`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression](AxisCompression.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices](NestedSlices.md)
