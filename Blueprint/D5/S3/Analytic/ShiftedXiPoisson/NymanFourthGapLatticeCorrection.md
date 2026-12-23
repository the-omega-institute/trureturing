# First cutoff correction of the fourth-gap lattice

## Abstract

The signed first cutoff coefficient of the zero-spectrum four-rate lattice sum.

**Theorem 1.1 (Signed coefficient with a bound in the scaled gap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection.fourthGap_lattice_first_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection.fourthGap_lattice_first_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Victor Guillemin and Shlomo Sternberg (2007). *Riemann sums over polytopes*. DOI: [10.5802/aif.2330](https://doi.org/10.5802/aif.2330). URL: <https://aif.centre-mersenne.org/item/AIF_2007__57_7_2183_0/>.

*Commentary.*

Fix real face exponents α, β and γ. Put A equal to the coordinate integral of the exponential on the unit triangle, so A is half the triangular probability average. Let L(a,b) be the unit-segment integral of exp(at+b(1−t)). Put S = L(α,β) + L(β,γ) + L(γ,α) and D = L(α,β) + γA.

For k ≥ 1 and 0 ≤ r < 1, the weighted zero-spectrum lattice sum is (1−r) times the order-k homogeneous sum divided by k². It differs from A + (S/2 − rD/(1−r))/k by at most C/[k²(1−r)²], with one nonnegative C for the fixed exponents. For zero face exponents, the coefficient is 3/2 − r/(1−r).

For fourth count j the triangular mesh has side 1−j/k. Two applications of Mathlib's trapezoidal error bound give the three edge integrals of that slice in lattice coordinates with half weight. Their unit-triangle values give S/2 and the difference enters the remainder. The derivative at side length one of the exponential integral over the triangle is D. Summing its linear shift using the first moment of the geometric weights gives −rD/(1−r). Keeping the factor 1−r in the second moment controls the slice errors and the omitted tail. The result covers coincident exponents and r = 0.

At fixed r, the continuous tetrahedral comparison contributes −D/(1−r) at order 1/k in the same normalization. The weighted lattice sum minus the continuum has correction (S/2 + D)/k with the same gap-dependent error order. The spectral, fixed-tail and depth corrections of the integrated mass require their own estimates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection.fourthGap_lattice_first_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate](NymanSimplexEndpointRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting](NymanThreeGapSplitting.md)
