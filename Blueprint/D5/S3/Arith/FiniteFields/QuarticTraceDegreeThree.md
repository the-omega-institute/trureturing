# Fernando–Kousik Question 6.2

## Abstract

For every e > 2, the polynomial in Fernando–Kousik Question 6.2 permutes a field of order 4^e exactly when e = 3.

**Definition 1.1 (The polynomial from Question 6.2).**

Lean statement: `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayedPolynomial`

*Formalization.* `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayedPolynomial` (`✓ std3`).

*Citation.* Neranga Fernando; Bhitali Kousik (2026). *A further study of polynomial $g_{n,q}$ over finite fields*. DOI: [10.48550/arXiv.2606.01037](https://doi.org/10.48550/arXiv.2606.01037). URL: <https://arxiv.org/abs/2606.01037v1>.

*Commentary.*

For q = 4 and e > 2, set n = 1 + 4^(e−2) + 4^(e−1) + 2·4^e and Sⱼ(X) = ∑_{0 ≤ i < j} X^(4^i). The displayed gₙ,₄ is Sₑ₋₁ Sₑ + S₂^(4^(e−2)) Sₑ₋₁ + Sₑ².

**Theorem 1.2 (Bijective evaluation exactly in degree three).**

Lean statement: `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff` (`✓ std3`). ∎

*Resolves.* `Problems/fernando-kousik-2026-question-6-2` (proved) by `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fernando-kousik-2026-question-6-2","declaration_gid":"D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Neranga Fernando; Bhitali Kousik (2026). *A further study of polynomial $g_{n,q}$ over finite fields*. DOI: [10.48550/arXiv.2606.01037](https://doi.org/10.48550/arXiv.2606.01037). URL: <https://arxiv.org/abs/2606.01037v1>.

*Commentary.*

Let e > 2 and let K be any field of order 4^e. Write T for the trace to the quartic subfield. The bijective Frobenius substitution z = x^(4^(e−2)) reduces evaluation to F(z) = zT(z) + z^5 + z^8. In even degrees, T(1) = 0, so 0 and 1 both give zero.

For e = 3, F(z) = z² + z⁸ + z¹⁷. The polynomial with exponents 2, 8, 14, 20, 26, 32, 35, 41 and 44 and all coefficients one is a left inverse modulo X^64 + X. The degrees 5, 7 and 9 have exact collision certificates over binary polynomial quotient fields, which transfer to every field of the corresponding order.

For odd e ≥ 11, put P(b) = b^9 + b^6 and R(b) = b^13 + b^10 + b^7. With Q = 4^e, elementary differencing bounds the quadratic sign sums by 8√Q using a polar radical of size at most 64. For phases with a nonzero R coefficient, each nonzero translate difference is of the same quadratic type, giving the bound 3Q^(3/4) on the original sums. Character orthogonality gives at least (Q − 24√Q − 36Q^(3/4))/16 > 0 elements b with T(P(b)) = 1 and T(R(b)) = 0.

Set d = b^4 + b and u = 1 + d³. The two trace conditions give d ≠ 0 and T(u) = T(b^4u) = 0. The sum of u^(4^(2j)) for 0 ≤ j ≤ (e−1)/2 gives y with y^4 + y = u. Then dy and dy + d are distinct inputs of trace zero with equal F values.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayedPolynomial`
- Truth anchor: `D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates](../../Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.md)
