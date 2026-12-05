# Fourth-gap estimate with fixed tail rates

## Abstract

The fourth-gap error estimate persists under fixed subcritical tails and shifts in order.

**Theorem 1.1 (Weighted error at shifted order).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail.fourthGap_uniform_fixedTail_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail.fourthGap_uniform_fixedTail_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix real exponents a, b and c and a finite list L of rates in [0, 1). For positive integer k, integer shift 0 ≤ i ≤ k, 0 ≤ r ≤ 1 and s ≥ 0, let λ = k(1 − r) and let B be the four rates r, exp(a/k), exp(b/k), exp(c/k). Write A for the tetrahedral probability average at a, b, c and −λ. There is a nonnegative constant C depending only on a, b, c and L. The difference between the order-(k − i) remainder on L followed by B, multiplied by (1 + s)/k³, and A/6 times the product of 1/(1 − t) over L has absolute value at most C(1 + i)/(k(1 + λ)).

The cutoff k determines all four moving rates throughout the order shifts. The consecutive-order increment is a three-rate remainder plus the four-rate remainder multiplied by exp(a/k) − 1. Both terms retain r. Multiplication by (1 + λ)(1 + s) bounds the three-rate remainder by a constant times k² and the four-rate remainder by a constant times k³. The displacement |exp(a/k) − 1| is at most a constant times 1/k. Summing the resulting weighted increment bound i times transfers the estimate at order k to order k − i.

Prepending a fixed rate t gives a first-order recurrence with coefficient t. If the input has comparison value T, the output has comparison value T/(1 − t). The reciprocal product bounds the order-zero remainder. Starting with that bound, the recurrence preserves an error estimate affine in the shift k − n at each order n ≤ k. Induction over L introduces a factor 1/(1 − t) into the comparison value for each rate and preserves both error weights. The bound includes order zero and allows empty tails and repeated rates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail.fourthGap_uniform_fixedTail_error`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail](NymanFiniteScaleTail.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer](NymanFourthGapSpectralTransfer.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting](NymanThreeGapSplitting.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail](NymanTwoGapFixedTail.md)
