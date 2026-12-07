# Optimal delay distributions for the pooled frame observation

## Abstract

Optimal delay distributions for the pooled frame observation.

**Theorem 1.1 (The triangular cosine law is a nonnegative square).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangle_positive_square`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangle_positive_square` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For positive n, adding 1/n to the triangular average gives the squared modulus of the sum of the first n+1 phasors, divided by n(n+1).

**Theorem 1.2 (Uniqueness of the minimax distribution).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangular_minimax_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangular_minimax_weights` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For n at least three and nonnegative weights of sum one, the uniform bound 3n/(n-2) over symmetric probability clocks and base delays holds exactly for the triangular distribution. Two-point clocks realize every phase, and double roots at the nonidentity roots of unity fix every coefficient.

**Theorem 1.3 (A finite symmetric clock attains the lower bound).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.minimax_attaining_clock`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.minimax_attaining_clock` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For n at least three, averaging the nonidentity roots of unity gives all of the first n cosine moments equal to -1/n. The resulting clock gives condition 3n/(n-2) at unit delay for every normalized distribution over those lags.

**Theorem 1.4 (One or two sampled lags can be singular).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.one_or_two_singular`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.one_or_two_singular` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, optimum for positive frame delays*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

For one or two permitted positive lags every normalized distribution has a symmetric probability clock making the pooled response singular.

[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.minimax_attaining_clock`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.one_or_two_singular`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangle_positive_square`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangular_minimax_weights`
- Dependency: [D5/S3/Zeros/Repulsion/FejerNearCollisionBound](../../../Zeros/Repulsion/FejerNearCollisionBound.md)
