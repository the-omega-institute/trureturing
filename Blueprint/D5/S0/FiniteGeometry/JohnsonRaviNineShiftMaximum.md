# Johnson–Ravi's nine-shift maximum

## Abstract

The sharp ordered additive triple count for nine shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable nine-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 2 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 9 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 9 (t - r) + r^2\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.result_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least two and natural t < 3^n, the theorem gives the maximum ordered triple count with nine shifts, including t = 0 and t divisible by nine.

CountTriples counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The greatest-element assertion includes an attaining pair of sets and the upper bound for every admissible pair.

The greedy score selection bounds the original count by zero and four complete opposite pairs. Write e(a) = t - |B ∩ (B-a)| and let E be the sum of e(a) for the four pair representatives. The selected nine shifts have score 9t - 2E.

Deleting each representative gives an admissible eight-shift set. The sharp eight-shift theorem bounds its deficit from below by D8(r) = 8r - r² + max(0, r-3, 2r-9), where r = t mod 9. Thus D8(r) + e(a) ≤ 2E for each of the four representatives. Summing yields 4D8(r) ≤ 7E. For every residue r modulo nine, twice the ceiling of 4D8(r)/7 equals r(9-r). This yields the nine-shift upper bound.

Take all nine shifts in a two-dimensional plane, whole plane cosets and an arbitrary r-point subset of a further coset. Each full coset contributes nine times its occupancy and the partial coset contributes r squared, giving exact attainment.

**Definition 1.2 (The nine-shift residue deficit).**

$$\forall r: \operatorname{ZMod}\left(9\right), \operatorname{deficitNine}\left(r\right) = \operatorname{val}\left(r\right) \cdot (9 - \operatorname{val}\left(r\right))$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.deficitNine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The value of a residue is its least nonnegative representative. The subtraction and multiplication are in the natural numbers.

**Theorem 1.3 (The ordered triple count plus the residue deficit).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, 2 \leq n \implies t < 3^{n} \implies \forall A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \forall B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 9 \implies \operatorname{card}\left(B\right) = t \implies \operatorname{shiftTripleCount}\left(A, B\right) + \operatorname{deficitNine}\left((t: \operatorname{ZMod}\left(9\right))\right) \leq 9 \cdot t$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.nine_orderedTriples_add_deficit_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The count is taken over ordered triples (a,b,b') in A times B times B with a+b=b'. The cast of t gives its residue modulo nine.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.deficitNine`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.nine_orderedTriples_add_deficit_le`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.result_nine`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum](JohnsonRaviEightShiftMaximum.md)
