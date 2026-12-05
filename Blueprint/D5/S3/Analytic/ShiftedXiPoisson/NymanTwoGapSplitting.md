# Two moving squared gaps at the critical radius

## Abstract

Two moving squared gaps at the critical radius

**Theorem 1.1 (Critical remainder mass for two splitting gaps).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting.twoGapSplitting_critical_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting.twoGapSplitting_critical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the positive depth a and the nonnegative integer m. Let b be the maximal depth rate with multiplicity d+1 and let v satisfy bv=1. At each positive cutoff k the two squared gaps are v exp(α/k) and v exp(β/k), with α and β arbitrary real numbers. The mass divided by k^(d+1) tends to the fixed-tie constant times the integral from zero to one of exp(xα+(1−x)β).

The two-rate remainder is a first divided difference. With distinct splitting parameters, each resolvent term in its numerator has an error bounded uniformly in the spectral argument. After division by the rescaled rate difference, the resulting error is small relative to the fixed double-root remainder. Multiplication by the nonnegative depth kernel preserves the comparison under integration. Equal parameters use common dilation.

The constant retains the maximal depth-rate multiplicity and the strictly smaller depth rates. The gap vector has exactly two coordinates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting.twoGapSplitting_critical_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](NymanHigherGapCorrections.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius](NymanMovingRadius.md)
