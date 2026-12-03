# Johnson–Ravi's nineteen-shift maximum

## Abstract

The sharp ordered additive triple count for nineteen shifts at every residue.

**Theorem 1.1 (The greatest attainable nineteen-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 4 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 19 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 19(t - r) + r^2 - 8\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n at least four and natural t below 3^n, CountTriples(A,B) counts ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has nineteen shifts and B has t points. Write r for t modulo 27 and use truncated subtraction. The published case has positive t and nonzero r. At residue zero the formula gives 19t.

For fixed B, use zero and nine opposite pairs selected in descending overlap order. The first eight pairs and zero obey the seventeen-shift bound. Both the deficit of the nineteen selected shifts and the target deficit are even. In a strict counterexample the ninth direction loses fewer than min(r,27-r,9) points.

If all shifts lie in a three-dimensional span, bound the score by the eight omitted cube shifts and combine the deficits of its affine cosets by cyclic subadditivity. Otherwise split at the first departure from rank three. Its directional deficit q bounds the sum of the three-slice spreads. The leading s shifts have horizontal deficit at most (s-1)q. The joint occupancy bound then excludes a strict nineteen-shift deficit.

For attainment, use the first nineteen cube shifts in base-three order. Each full cube coset contributes 19 times its occupancy. The first r points of a further coset attain the residual contribution.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum](JohnsonRaviEighteenShiftMaximum.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate](JohnsonRaviNineteenCertificate.md)
