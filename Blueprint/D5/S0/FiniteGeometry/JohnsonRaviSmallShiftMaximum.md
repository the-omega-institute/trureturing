# Johnson–Ravi's four-, five-, and six-shift maxima

## Abstract

The sharp ordered additive triple count for four, five, or six shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable triple count).**

$$\forall n: \mathbb{N}, \forall s: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 3 \leq n \land 4 \leq s \land s \leq 5 \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = s \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, s (t - r) + r^2 - (9 - s) \times \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result` (`✓ std3`). ∎

*Resolves.* `Problems/johnson-ravi-problem-7-1-small-shift-maximum` (proved) by `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least three, s equal to four or five, and natural t < 3^n, the theorem gives the greatest element of the set of literal ordered triple counts obtained from subsets A and B of F_3^n with cardinalities s and t. CountTriples counts ordered triples (a,b,b') in A times B times B with a+b=b'.

Write r for t modulo nine. The greatest attainable count is s(t-r)+r^2 less the product of 9-s and the maximum of 0, r-3 and 2r-9. The IsGreatest assertion includes both an attaining pair of sets and the upper bound for every admissible pair.

For fixed B, the shift score c(a) is the cardinality of B intersected with B-a. The zero shift is largest and opposite shifts have equal score. Thus a maximizing four-shift set uses 0,u,-u,v, while a maximizing five-shift set also uses -v. The two directions preserve the affine cosets of their nine-point span.

The finite nine-point calculation assigns each occupancy m its exact deficit D_s(m). The two-direction line counts give the rows D_4 and D_5, complementation gives symmetry, and residue subadditivity combines cosets. The resulting upper bound is attained by filling complete cosets and one extremal partial coset. Proposition 5.1 and Remarks 5.4–5.5 supply the earlier lower construction and established residue cases. The plane bound gives exact values at residues two, four, five and seven for both sizes beyond the small and complementary endpoints.

**Theorem 1.2 (The greatest attainable six-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 2 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 6 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 6 (t - r) + r^2 - 3 \times \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result_six` (`✓ std3`). ∎

*Resolves.* `Problems/johnson-ravi-problem-7-1-small-shift-maximum` (proved) by `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result_six`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result_six","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least two and natural t < 3^n, the theorem gives the maximum ordered triple count with six shifts, including t = 0 and t divisible by nine.

The shift scores allow zero, two opposite pairs and one further signed shift to dominate any six shifts. In rank two the nine shift scores sum to the square of the plane occupancy m. The three occupied line sizes for any omitted shift give its score at least max(0,m-3,2m-9).

In rank three the five-shift bound applies in each of the three horizontal planes. The third-axis contribution is bounded by the sum of the three pairwise minima of the slice occupancies. An inequality on occupancies from zero through nine combines these bounds into the six-shift deficit.

Cyclic subadditivity combines the coset deficits. Complete plane cosets and a partial coset formed from consecutive full rows and one partial row attain the bound. The three omitted shifts advance the row coordinate, and each attains the minimum omitted score in the partial coset.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result_six`
