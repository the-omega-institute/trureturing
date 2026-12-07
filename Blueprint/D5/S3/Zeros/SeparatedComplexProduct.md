# Separated Complex Products

## Abstract

A product lower bound and a logarithmic-derivative estimate for separated imaginary centers.

**Definition 1.1 (Signed imaginary centers).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.center`

*Formalization.* `D5/S3/Zeros/SeparatedComplexProduct.center` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For ω from Fin k to ℝ and (i, b) in Fin k × Bool, `center ω (i, b)` is ω(i)I when b is false and −ω(i)I when b is true, with ω(i) cast to ℂ.

**Theorem 1.2 (Distinct signed centers are more than eight apart).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.center_separated`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.center_separated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ω map Fin k to ℝ, with 4 < ω(i) for every i and 16ω(i) < ω(j) whenever j.val = i.val + 1. For distinct p, q in Fin k × Bool, 8 < ‖center ω p − center ω q‖.

Opposite signs at the same index differ by 2ω(i) in magnitude. At different indices, the reverse triangle inequality bounds the distance below by the difference of the frequencies. The adjacent gap and strict monotonicity give 16ω(i) < ω(j) for every i < j.

**Theorem 1.3 (The real part controls distance to a signed center).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.norm_sub_center_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.norm_sub_center_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For ω from Fin k to ℝ, t in ℂ with Re(t) ≤ −1/k, and p in Fin k × Bool, 1/k ≤ ‖t − center ω p‖. Here k is cast to ℝ.

The center has zero real part. Apply Mathlib's `Complex.abs_re_le_norm` to the difference.

**Theorem 1.4 (Quadratic factors from signed pairs).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.prod_sub_center_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.prod_sub_center_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every ω from Fin k to ℝ and t in ℂ, ∏ₚ (t − center ω p) = ∏ᵢ (t² + ω(i)²), with p ranging over Fin k × Bool, i over Fin k, and the real squares cast to ℂ.

Apply Mathlib's `Fintype.prod_prod_type` and `Fintype.prod_bool`. The two signed factors at i multiply to t² + ω(i)² by I² = −1.

**Theorem 1.5 (A lower bound for the quadratic product).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.norm_prod_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.norm_prod_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a positive natural number, ω map Fin k to ℝ, and L be real. Suppose 4 < ω(i) and ω(i)² ≤ L for every i, and 16ω(i) < ω(j) whenever j.val = i.val + 1. For t in ℂ with Re(t) ≤ −1/k, the norm of ∏ᵢ (t² + ω(i)²) is at least (∏ᵢ max(‖t‖², ω(i)²)) / (4ᵏ · k² · L). The products range over Fin k and the denominator is real.

The frequency gap allows at most one ω(i) in [‖t‖/2, 2‖t‖]. Outside this interval each signed distance is at least max(‖t‖, ω(i))/2 by the reverse triangle inequality. Inside it, both distances are at least 1/k and the weight max(‖t‖², ω(i)²) is at most 4L. Multiply the factor bounds. When the interval contains no frequency, any index can absorb the single loss k²L ≥ 1.

**Theorem 1.6 (Logarithmic derivative of a finite linear product).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.derivative_eval_div_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.derivative_eval_div_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a type ι with a Fintype instance, c from ι to ℂ, and t in ℂ with t − c(i) ≠ 0 for every i, let E = ∏ᵢ (X − C(c(i))) over ℂ. Then E′(t) / E(t) = ∑ᵢ 1 / (t − c(i)).

Mathlib's `Polynomial.derivative_prod_finset` expands the numerator into products with one factor omitted. After evaluation, cancel the nonzero product of the remaining factors in each summand.

**Theorem 1.7 (Half-plane distance to an imaginary center).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.one_div_le_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.one_div_le_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive natural k and c, t in ℂ with Re(c) = 0 and Re(t) ≤ −1/k, 1/k ≤ ‖t − c‖, with k cast to ℝ.

The real part of t − c equals Re(t). Mathlib's `Complex.abs_re_le_norm` bounds its magnitude by the norm of the difference.

**Theorem 1.8 (A bound for the sum of reciprocal differences).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.norm_sum_reciprocal_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.norm_sum_reciprocal_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a positive natural number and ι a type with a Fintype instance of cardinality 2k. Let c map ι to ℂ with Re(c(i)) = 0 for every i and 8 < ‖c(i) − c(j)‖ for all i ≠ j. For t in ℂ with Re(t) ≤ −1/k, ‖∑ᵢ 1 / (t − c(i))‖ < 3k/2.

Choose a nearest center using Mathlib's `Finset.exists_min_image`. Its reciprocal contributes at most k by `one_div_le_distance`. Separation and the triangle inequality put every other center more than four away, so the triangle inequality bounds the sum by k + (2k − 1)/4 < 3k/2.

**Theorem 1.9 (Logarithmic derivative and derivative perturbation bounds).**

Lean statement: `D5/S3/Zeros/SeparatedComplexProduct.bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/SeparatedComplexProduct.bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a positive natural number and ι a type with a Fintype instance of cardinality 2k. Let c map ι to ℂ with Re(c(i)) = 0 for every i and 8 < ‖c(i) − c(j)‖ for all i ≠ j. For t in ℂ with Re(t) ≤ −1/k, define E = ∏ᵢ (X − C(c(i))) and P = E + C(1/(2k)) · E′ over ℂ. Then ‖E′(t) / E(t)‖ < 3k/2 and ‖E(t)‖/4 ≤ ‖P(t)‖.

The distance bound makes every factor nonzero at t. Apply `derivative_eval_div_eq_sum` and `norm_sum_reciprocal_lt`. The resulting bound makes the perturbation smaller in norm than 3‖E(t)‖/4. The reverse triangle inequality gives the claimed lower bound.

## References

- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.bounds`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.center`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.center_separated`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.derivative_eval_div_eq_sum`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.norm_prod_lower_bound`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.norm_sub_center_ge`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.norm_sum_reciprocal_lt`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.one_div_le_distance`
- Truth anchor: `D5/S3/Zeros/SeparatedComplexProduct.prod_sub_center_eq`
