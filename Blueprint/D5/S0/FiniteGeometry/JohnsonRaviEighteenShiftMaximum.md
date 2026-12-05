# Johnson–Ravi's eighteen-shift maximum

## Abstract

The sharp ordered additive triple count for eighteen shifts at every residue.

**Theorem 1.1 (The greatest attainable eighteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 18 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 18(t - r) + r^2 - 9\operatorname{max}\left(r - 9, 2r - 27\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has eighteen shifts and B has t points. Write r for t modulo 27 and use truncated subtraction. The published case has positive t and nonzero r. At residue zero the formula gives 18t.

For fixed B, use zero, eight greedy opposite pairs and one best remaining shift. The seventeen-shift bound shows that a strict counterexample must lose fewer than min(r,27-r,9) points in the last shift. A three-dimensional span is handled by the nine omitted cube shifts and cyclic subadditivity across its affine cosets.

At the first departure from rank three, the preceding symmetric shift set has size 7, 9, 11, 13, 15 or 17. With q the departing shift deficit, the sum of the three-slice spreads is at most q, each horizontal direction in each fiber loses at most q points, and the total horizontal deficit is at most (s-1)q for prefix size s.

The strengthened nine-shift cube bound uses either three directions in a plane or four independent triples of directions. The cap-three and cap-four seven-shift exceptions use the support of saturated three-point slices. In the cap-eight eleven-shift case, saturation forces the two singleton slices and the nine-point slice into a difference-set constraint incompatible with the spanning shift set and the directional caps. The joint occupancy inequalities then exclude every strict deficit at either sign of each residue.

For attainment, the first eighteen cube shifts in base-three order give 18 times the occupancy on full cube cosets. The first r points of one further coset attain the residual contribution.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate](JohnsonRaviEighteenCertificate.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum](JohnsonRaviSeventeenShiftMaximum.md)
