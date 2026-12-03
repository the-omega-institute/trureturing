# Singular right endpoints for odd Nyman sampling sizes

## Abstract

Every odd finite Nyman sampling size at least three has a singular design with deepest node one.

**Theorem 1.1 (A singular right endpoint exists at every odd size).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign.singular_right_endpoint_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign.singular_right_endpoint_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

For each odd M at least three, there are M strictly increasing positive depths with last depth one. The coefficient of degree M minus one in the Lagrange interpolant of H(r) = (1 + √(1 − r))²/r² at these depths is zero.

Start with a singular interior grid and translate it until its last depth is one. Strict decrease makes the coefficient negative there. Keep the tail fixed and vary the first depth t down toward zero. The gaps in the barycentric denominators stay nonzero, so t² times the coefficient extends continuously to t = 0. The first summand at zero is four divided by the product of the negatives of the fixed depths. This quantity is positive because M minus one is even. All other summands vanish there. The intermediate value theorem gives a zero at a positive first depth while the last depth stays one.

Subtracting the first depth gives a fixed-offset grid whose admissible right endpoint is singular. Thus the conditions of the separate inverse square-root law are attained at every odd size. The witness depends on the finite size and gives existence of a sampling design.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign.singular_right_endpoint_exists`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient](TranslatedSamplingCoefficient.md)
