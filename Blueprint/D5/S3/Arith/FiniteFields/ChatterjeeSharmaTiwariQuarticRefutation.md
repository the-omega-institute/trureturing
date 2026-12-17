# Chatterjee–Sharma–Tiwari's quartic question

## Abstract

Over the field of order five, the pair (0, 3) defeats the proposed quartic sufficiency.

**Definition 1.1 (The proposed sufficiency).**

Lean statement: `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.claim`

*Formalization.* `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.claim` (`✓ std3`).

*Citation.* Kaustav Chatterjee; Rajendra K. Sharma; Shailesh K. Tiwari (2025). *$r$-primitive $k$-normal polynomials over finite fields with last two coefficients prescribed*. DOI: [10.48550/arXiv.2501.04999](https://doi.org/10.48550/arXiv.2501.04999). URL: <https://arxiv.org/abs/2501.04999v3>.

*Commentary.*

The first question of §5 in arXiv:2501.04999v3 asks whether q^4 ≡ 1 modulo 3 and q ≡ 1 modulo 4 suffice in degree four. Section 4 quantifies over every a in the field of order q and every nonzero b in that field. It asks for inverse trace a/b and norm b. By Lemma 3.1 these prescribe the linear coefficient −a and the constant coefficient b.

Section 1 defines 3-primitivity by multiplicative order (q^4 − 1)/3 and 1-normality by dimension three for the base-field span of x, x^q, x^(q²), and x^(q³). The claim uses native norm and trace in arbitrary finite fields and degree-four extensions.

**Theorem 1.2 (The counterexample over the field of order five).**

Lean statement: `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/chatterjee-sharma-tiwari-2025-quartic` (refuted) by `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chatterjee-sharma-tiwari-2025-quartic","declaration_gid":"D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kaustav Chatterjee; Rajendra K. Sharma; Shailesh K. Tiwari (2025). *$r$-primitive $k$-normal polynomials over finite fields with last two coefficients prescribed*. DOI: [10.48550/arXiv.2501.04999](https://doi.org/10.48550/arXiv.2501.04999). URL: <https://arxiv.org/abs/2501.04999v3>.

*Commentary.*

Both congruences hold at q = 5. For (a,b) = (0,3), a root would have order 208, inverse trace zero, and norm 3. The native norm is the 156th power, and the native inverse trace is the sum of the four Frobenius conjugates of x⁻¹.

Set z = x⁻⁴. The order and norm give order 52 and z^13 = 3. Then z^26 = −1, and the inverse trace reduces to z^5(1−z) = 1+z. Squaring and multiplying by z³ gives z³(1+z)² − 3(1−z)² = 0. In characteristic five the left side factors as (z+2)(z⁴+z²+1). Hence z = 3 or z⁶ = 1. Since 3⁴ = 1, both cases contradict order 52. The obstruction already holds before imposing 1-normality.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.claim`
- Truth anchor: `D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result`
