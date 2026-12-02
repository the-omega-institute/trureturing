# Strict increase for Kimberling's A289262

## Abstract

The coefficients of Kimberling's original reciprocal floor series are strictly increasing.

**Definition 1.1 (The original denominator).**

$$\forall n \in \mathbb{N},\; \operatorname{coeff}\left(n, \mathrm{floorSeries}\right) = (-1)^{n} \cdot \lfloor\frac{11 \cdot (n + 1)}{7}\rfloor$$

*Formalization.* `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.floorSeries` (`✓ std3`).

*Citation.* Clark Kimberling, Colin Barker, and the OEIS contributors (2017). *OEIS A289262, coefficients of a reciprocal floor series*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A289/A289262.seq>.

*Commentary.*

Kimberling's denominator is a formal series over the integers. Its degree-zero coefficient is floor(11/7) = 1, and its signs alternate from positive.

**Definition 1.2 (The strict-increase claim).**

$$\mathrm{claim} \Leftrightarrow \left(\left(\exists A \in \mathbb{Z}[[X]],\; A \cdot \mathrm{floorSeries} = 1 \land \left(\forall B \in \mathbb{Z}[[X]],\; B \cdot \mathrm{floorSeries} = 1 \Rightarrow B = A\right)\right) \land \left(\forall A \in \mathbb{Z}[[X]],\; A \cdot \mathrm{floorSeries} = 1 \Rightarrow \left(\forall n \in \mathbb{N},\; \operatorname{coeff}\left(n, A\right) < \operatorname{coeff}\left(n + 1, A\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling, Colin Barker, and the OEIS contributors (2017). *OEIS A289262, coefficients of a reciprocal floor series*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A289/A289262.seq>.

*Commentary.*

The inverse exists uniquely over the integers. Its coefficient of degree n is the term of index n, so the comparison includes the pair at indices zero and one.

**Theorem 1.3 (Proof of strict increase).**

$$\left(\exists A \in \mathbb{Z}[[X]],\; A \cdot \mathrm{floorSeries} = 1 \land \left(\forall B \in \mathbb{Z}[[X]],\; B \cdot \mathrm{floorSeries} = 1 \Rightarrow B = A\right)\right) \land \left(\forall A \in \mathbb{Z}[[X]],\; A \cdot \mathrm{floorSeries} = 1 \Rightarrow \left(\forall n \in \mathbb{N},\; \operatorname{coeff}\left(n, A\right) < \operatorname{coeff}\left(n + 1, A\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a289262-strict-increase` (proved) by `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a289262-strict-increase","declaration_gid":"D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling, Colin Barker, and the OEIS contributors (2017). *OEIS A289262, coefficients of a reciprocal floor series*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A289/A289262.seq>.

*Commentary.*

Let F be the denominator, P = 1 − 3x + 4x² − 6x³ + 7x⁴ − 9x⁵ + 11x⁶ its first seven terms and S = Σ (−x)^n for n ≥ 0. The floor increases by 11 under the seven-step shift and the sign reverses, giving F = P − x⁷(F + 11S). Multiplication by 1 + x, using (1 + x)S = 1, gives D = (1 + x)(1 + x⁷)F = 1 − 2x + x² − 2x³ + x⁴ − 2x⁵ + 2x⁶. The inverse A of F therefore satisfies DA = 1 + x + x⁷ + x⁸. Coefficient comparison gives a₀ through a₈ as 1, 3, 5, 9, 18, 36, 71, 138, 268. For n ≥ 9 the same identity gives aₙ − aₙ₋₁ = (aₙ₋₁ − aₙ₋₂) + aₙ₋₃ + (aₙ₋₃ − aₙ₋₄) + 2(aₙ₋₅ − aₙ₋₆). Strong induction gives positive coefficients and strictly positive adjacent differences.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.claim`
- Truth anchor: `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.floorSeries`
- Truth anchor: `D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result`
