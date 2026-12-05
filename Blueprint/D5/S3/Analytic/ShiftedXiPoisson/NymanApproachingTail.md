# A moving subcritical tail in the three-gap critical limit

## Abstract

A moving subcritical tail in the three-gap critical limit

**Theorem 1.1 (Critical mass with three splitting gaps and a moving tail rate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail.threeGapSplitting_approachingTail_critical_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail.threeGapSplitting_approachingTail_critical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive depth parameter a. Let b be the largest depth rate, with multiplicity d+1, and set v=1/b. At cutoff k, take squared gap rates v exp(α/k), v exp(β/k), v exp(γ/k), and v r_k, followed by N fixed squared rates strictly less than v. The three exponents are fixed real numbers. Require 0 ≤ r_k < 1 and k(1−r_k) tending to infinity.

The mass at gap index N+3 multiplied by 1−r_k and divided by k^(d+2) tends to b times the fixed triple-tie constant for the original N+3 gaps, times the average of exp(xα+yβ+(1−x−y)γ) on the coordinate triangle. This average uses twice Lebesgue measure on the triangle.

For the three splitting rates and fixed tail, each remainder order increment is bounded uniformly by a constant times k+1. After division by (k+1)^2, a shift by j thus changes the normalized value by at most a constant times j/(k+1). The first moment of the geometric weights controls the sum of these errors. The terminal mass is at most 1/[k(1−r_k)] for positive k. The same depth kernel supplies an integrable bound and the additional gap contributes a factor b.

The result allows repeated or zero fixed rates and coincident exponents. It applies to a nonconvergent sequence of tail rates when the stated divergence still holds. Bounded k(1−r_k) is a separate scaling regime.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail.threeGapSplitting_approachingTail_critical_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting](NymanThreeGapSplitting.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail](NymanTwoGapFixedTail.md)
