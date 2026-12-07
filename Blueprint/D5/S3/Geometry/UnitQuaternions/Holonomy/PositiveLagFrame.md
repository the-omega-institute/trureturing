# Frobenius gains of the native quarter turns

## Abstract

Frobenius gains and condition number of the native quarter-turn frame.

**Theorem 1.1 (The four gains of the actual quarter-turn response).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.pooled_response_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.pooled_response_decomposition` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For pooled visibility g the gains are 1 on scalars, (1+g)/2 on trace-free diagonals, (2+g)/3 on skew matrices, and (1+2g)/3 on symmetric matrices with zero diagonal.

**Theorem 1.2 (The condition number of the matrix response).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.frobenius_condition_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.frobenius_condition_eq` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For visibility between -1/2 and 1, the largest Frobenius gain is one and the smallest is (1+2g)/3. The condition number is infinite at g=-1/2.

[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.frobenius_condition_eq`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.pooled_response_decomposition`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign](PositiveLagFrameDesign.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Conditioning](SingularTangentContinuation/Conditioning.md)
