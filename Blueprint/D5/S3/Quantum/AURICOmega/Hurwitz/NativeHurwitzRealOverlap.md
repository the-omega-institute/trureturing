# The interval of signed overlaps

## Abstract

Signed real overlap under a bilateral unit-quaternion action.

**Theorem 1.1 (Scalar products give the center and imaginary norms give the radius).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap.signed_overlap_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap.signed_overlap_interval` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

Let α and β be the scalar parts of the two unit factors. On the real unit sphere the signed overlap fills the closed interval centered at αβ with radius sqrt(1 − α²) sqrt(1 − β²). Quaternion conjugation preserves the scalar coordinate and reaches every point on its imaginary sphere. Projecting that sphere onto the second imaginary factor yields the interval.

[Book derivation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407651273)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap.signed_overlap_interval`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionTwoPointHomogeneity](../QuaternionTwoPointHomogeneity.md)
