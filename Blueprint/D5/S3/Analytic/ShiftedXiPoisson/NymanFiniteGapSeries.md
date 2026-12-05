# Convergence of the finite-gap series

## Abstract

Convergence of the finite-gap series

**Theorem 1.1 (The largest inverse pole scale and the largest squared gap give the convergence boundary).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries.finite_gap_series_convergence`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries.finite_gap_series_convergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive depth parameter a, an integer m ≥ 0, and a nonempty finite real gap vector p. Let v be the largest squared gap and b the largest inverse scale among the two unit poles and the m poles at scale a. Thus b = 1 when m = 0, and b = max(1, 1/a) otherwise.

The coefficient sequence lists hₖJ_(L+k) in degree 2k and −C_(L+k)Kₖ in degree 2k + 1. When bv < 1, choose b < d < t with tv < 1. The positive resolvent coefficients have a geometric bound at scale d, and the exponential moment at t bounds the normalized integer moments by a constant times t^(−k). Integrating the Cauchy profile bounds Jⱼ by 2(Cⱼ + Cⱼ₋₁) and Kₖ by 2(hₖ + hₖ₊₁). Both kinds of coefficients have a common summable geometric majorant. There exist C ≥ 0 and 0 ≤ ρ < 1 such that 0 ≤ Aₖ₊₁ ≤ Cρ^(k+1) for every k. Telescoping the recurrence and letting the remainder tend to zero gives the original finite-gap integral.

At bv ≥ 1, a maximizing pole supplies a lower bound proportional to bᵏ. A single maximizing gap coordinate supplies the lower bound Kₖ ≥ 2v^(k+1/2) from its unit-exponential moment. There is a c > 0 such that the coefficient in degree 2k+1 is at most −c for every k, including at bv = 1. The criterion applies to the individual coefficients with repeated or zero gaps.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries.finite_gap_series_convergence`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](NymanHigherGapCorrections.md)
