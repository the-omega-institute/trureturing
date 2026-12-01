# Johnson–Ravi's six-shift maximum

## Abstract

The sharp ordered additive triple count for six shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable six-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 2 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 6 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 6 (t - r) + r^2 - 3 \times \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.result_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least two and natural t < 3^n, the theorem gives the maximum ordered triple count with six shifts, including t = 0 and t divisible by nine.

The shift scores allow zero, two opposite pairs and one further signed shift to dominate any six shifts. In rank two the nine shift scores sum to the square of the plane occupancy m. The three occupied line sizes for any omitted shift give its score at least max(0,m-3,2m-9).

In rank three the five-shift bound applies in each of the three horizontal planes. The third-axis contribution is bounded by the sum of the three pairwise minima of the slice occupancies. An inequality on occupancies from zero through nine combines these bounds into the six-shift deficit.

Cyclic subadditivity combines the coset deficits. Complete plane cosets and a partial coset formed from consecutive full rows and one partial row attain the bound. The three omitted shifts advance the row coordinate, and each attains the minimum omitted score in the partial coset.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.result_six`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum](JohnsonRaviSmallShiftMaximum.md)
