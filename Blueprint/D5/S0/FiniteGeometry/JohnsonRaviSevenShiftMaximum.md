# Johnson–Ravi's seven-shift maximum

## Abstract

The sharp ordered additive triple count for seven shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable seven-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 2 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 7 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 7 (t - r) + r^2 - 2 \times \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum.result_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least two and natural t < 3^n, the theorem gives the maximum ordered triple count with seven shifts, including t = 0 and t divisible by nine.

CountTriples counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The greatest-element assertion includes an attaining pair of sets and the upper bound for every admissible pair.

The shift scores allow zero and three opposite pairs to dominate any seven shifts. In rank two the nine shift scores sum to the square of the plane occupancy m. Each of the two omitted shifts scores at least max(0,m-3,2m-9).

In rank three the five-shift bound applies in each of the three horizontal planes. The two opposite vertical shifts contribute at most twice the sum of the three pairwise minima of the slice occupancies. An inequality on occupancies from zero through nine combines these bounds into the seven-shift deficit.

Cyclic subadditivity combines the coset deficits. Complete plane cosets and a partial coset formed from consecutive full rows and one partial row attain the bound. The attaining shifts omit the two opposite vertical shifts, which have equal scores and both attain the minimum omitted score.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum.result_seven`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum](JohnsonRaviSixShiftMaximum.md)
