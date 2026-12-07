# Fixed tails for three positive Nyman sampling depths

## Abstract

The confluent coefficient determines the singularity region for all three-node tails.

**Theorem 1.1 (Classify three-node grids with a prescribed last depth).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold.fixed_last_depth_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold.fixed_last_depth_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

For ordered depths 0 < t < a < b ≤ 1, let D be the quadratic coefficient of the interpolant of the Nyman kernel. Put y = (1 − sqrt(1 − a))/2 and z = (1 − sqrt(1 − b))/2. There is exactly one singular first depth if and only if y exceeds (1 − 4z + sqrt(1 + 8z))/4. At and below that cutoff, D is strictly positive throughout the admissible first-depth interval.

With p = sqrt(1 − a) and q = sqrt(1 − b), the confluent coefficient is the derivative of H(x)/(x − b) at a plus H(b) divided by the square of b − a. The kernel identity H(a) = 1/(1 − p) squared and the quotient derivative give the numerator −1 + 3p + 2q − (p + q) squared over the positive denominator p(1 − p) cubed times (1 − q) squared times (p + q) squared. The numerator is twice the quadratic y + 2z − 2(y + z) squared. The smaller root lies below the permitted y interval and the larger root gives the cutoff.

Admissible middle depths have 0 < y < z. The larger root lies below z exactly when the quadratic evaluated at z is negative. That value is z(3 − 8z), so this happens for z > 3/8, or b > 15/16. A y strictly between the cutoff and z corresponds to the actual depth a = 4y(1 − y). Equality in the last-depth bound leaves no admissible singular grid.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold.fixed_last_depth_classification`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth](NymanConfluentFirstDepth.md)
