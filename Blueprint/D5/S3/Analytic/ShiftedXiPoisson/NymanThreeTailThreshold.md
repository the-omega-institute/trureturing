# The three-node threshold at depth one

## Abstract

An explicit confluent coefficient determines the sharp middle-depth threshold.

**Theorem 1.1 (Classify three-node grids ending at depth one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold.singular_first_depth_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold.singular_first_depth_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Fix an intermediate depth a in (0, 1). For each first depth t in (0, a), let D(t) be the coefficient of degree two of the interpolant of the Nyman kernel H at t, a and 1. Exactly one admissible t has D(t) = 0 if and only if a exceeds (3 sqrt(5) − 5)/2. Every admissible t has D(t) > 0 if and only if a is at or below this threshold.

The confluent formula combines the two terms at t and a as t tends to a. The remaining depth is one, so the limit is the derivative of H(x)/(x − 1) at a plus H(1)/(1 − a) squared. With s = sqrt(1 − a), the kernel equals 1/(1 − s) squared. The quotient derivative gives the numerator 3s − 1 − s squared over the positive denominator s cubed times (1 − s) cubed.

Writing c = (3 − sqrt(5))/2 factors the numerator into (s − c)(3 − s − c). The second factor is positive, so the limit is negative exactly when a > 1 − c squared. The fixed-tail criterion gives uniqueness on that side and strict positivity on the other, including equality. The calculation concerns three sampling depths with last depth one.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold.singular_first_depth_iff`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth](NymanConfluentFirstDepth.md)
