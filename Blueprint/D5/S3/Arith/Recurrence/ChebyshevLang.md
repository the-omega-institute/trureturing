# Lang's fifth-power Chebyshev conjectures

## Abstract

Lang's fifth-power Chebyshev conjectures for the integer polynomials H and h.

**Theorem 1.1 (Exact polynomial quotients and evaluation for positive indices).**

$$\forall n\in\mathbb{N}, 0<n \implies \operatorname{P}\left(n\right) \ne 0 \land (\exists H,h\in\mathbb{Z}[y], \operatorname{deg}\left(H\right) = 3n \land \operatorname{deg}\left(h\right) = 3n \land \operatorname{h}\left(-1\right) = -14 \land \operatorname{H}\left(x^{2}\right) = \frac{\operatorname{N}\left(n\right)}{\operatorname{P}\left(n\right)^{2}} \land \operatorname{h}\left(x^{2}\right) = \frac{\operatorname{N}\left(n\right)}{\operatorname{P}\left(n\right)^{2}}+3\operatorname{Z}\left(n\right)-8\operatorname{Z}\left(n\right)^{2}-4\operatorname{Z}\left(n\right)^{3})$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a220671-a220672-lang-fifth-power` (proved) by `D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a220671-a220672-lang-fifth-power","declaration_gid":"D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Wolfdieter Lang (2013). *OEIS A220671, coefficient array for the fifth-power Chebyshev quotient H*. URL: <https://oeis.org/history/view?seq=A220671&v=26>.

*Acknowledgement.* Wolfdieter Lang (2013). *OEIS A220672, coefficient array for the fifth-power Chebyshev polynomial h*. URL: <https://oeis.org/history/view?seq=A220672&v=13>.

*Commentary.*

Let x be the indeterminate in the fraction field of the integer polynomial ring and write y = x². Use S₋₁ = 0, S₀ = 1 and Sⱼ₊₁ = xSⱼ − Sⱼ₋₁. Set Z(n) = (−1)ⁿS₂ₙ(x), P(n) = (1 − Z(n))/x² and N(n) = (x² − 3)(x⁴ − 5x² + 5) times the sum of (−1)ᵏ(S₂ₖ₋₁(x)/x)⁵ for 0 ≤ k ≤ n. A220671 defines the factor as the product of 2T₂ⱼ₊₁(x/2)/x for j = 0, 1, 2. The three factors are 1, x² − 3 and x⁴ − 5x² + 5. The k = 0 summand is zero. The entries assign the zeroth row separately, and the quotient assertion starts at n = 1.

Write Cₙ(y) for Z(n) and Wₖ(y) for (−1)ᵏ⁺¹S₂ₖ₋₁(x)/x. The odd subsequence gives W₀ = 0, W₁ = 1 and Wₖ₊₂ = (2 − y)Wₖ₊₁ − Wₖ. Then Cₙ = Wₙ₊₁ − Wₙ. The recurrence gives Cₙ(0) = 1 and degree n, so Pₙ = (1 − Cₙ)/y has degree n − 1 for positive n. The recurrence preserves Wₖ₊₁² − WₖWₖ₊₂ = 1, which yields CₖCₖ₊₁ = 1 − yWₖ₊₁².

For Q(z) = (y − 3)z⁵ − 5(y − 2)z³ + (10y − 15)z, expand the difference of powers. Using Cₖ₊₁ − Cₖ = −yWₖ₊₁, this gives Q(Cₖ₊₁) − Q(Cₖ) = −y³(y − 3)(y² − 5y + 5)Wₖ₊₁⁵. The sum telescopes to Q(Cₙ) − Q(1). The factorization Q(z) − Q(1) = (z − 1)²[y(z³ + 2z² − 2z − 6) − (z − 1)(3z² + 9z + 8)] gives the squared divisor. Substitute Cₙ − 1 = −yPₙ and cancel y³ in the integer polynomial ring.

The resulting H is Cₙ³ + 2Cₙ² − 2Cₙ − 6 + Pₙ(3Cₙ² + 9Cₙ + 8). The corresponding h is −14 + (y + 1)Pₙ(3Cₙ² + 9Cₙ + 8). The cubic term determines the degree of H, and the product determines the degree of h. The factor y + 1 gives the evaluation of h.

A separate comment in A220671 prints (1 + F₂ₙ₊₁)² in the denominator of its Fibonacci evaluation. The defining Pₙ gives (1 − F₂ₙ₊₁)². At n = 1 the polynomial H evaluates to 44 at y = −1, while the printed plus-sign formula gives 44/9.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power`
