# The singular first depth of a prescribed Nyman tail

## Abstract

A confluent divided difference gives an exact sign test for an admissible singular first depth.

**Theorem 1.1 (Classify odd grids with a fixed tail by the confluent coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth.confluent_fixed_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth.confluent_fixed_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Fix a depth a in (0, 1) and a finite set B of depths strictly above a and at most one. The full grid consists of B, a and a moving first depth t in (0, a). For odd grid size M, let D(t) be the degree-(M − 1) coefficient of the interpolant of the Nyman kernel H.

Let Q(x) be the product of x − b over b in B. The two Lagrange terms attached to t and a combine into the secant quotient of H divided by Q. As t increases to a, their sum tends to the derivative of H divided by Q at a. Each remaining term tends to H(b) divided by the square of b − a times the product of b − z over the other nodes z in B. Their sum with the derivative gives the finite limit L. The derivative is evaluated only at a, so a simple fixed node may equal one.

The coefficient is positive sufficiently near zero because its moving Lagrange term has a positive second-order pole. The fixed-tail secant bound extends to the limit and gives D(t) ≥ L + 2(a − t) for t in (0, a). Continuity and strict decrease give exactly one zero when L is negative. When L is nonnegative, every admissible first depth has positive coefficient. The repeated node defines the limit of the coefficient, while sampling and the zero count use distinct depths.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth.confluent_fixed_tail`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient](TranslatedSamplingCoefficient.md)
