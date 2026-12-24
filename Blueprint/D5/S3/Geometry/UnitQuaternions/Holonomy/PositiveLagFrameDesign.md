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

**Theorem 1.5 (The least origin weight for equally timed exposures).**

$$\left(\sum_{k=0}^{n} a_{k} = 1 \land \left(\forall y \in \mathbb{R},\; 0 \le \operatorname{A}\left(y\right)\right)\right) \Rightarrow \frac{1}{n + 1} \le \operatorname{a}\left(0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.common_lift_origin_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The score sums the products of the weights a(k) and cos(k times the phase) from k=0 through n. The weights add to one and the score is nonnegative at every phase. When n is positive, the n nonidentity roots of unity give each positive harmonic mean minus one over n. Averaging gives the bound. When n is zero, the whole mass is at the origin.

**Theorem 1.6 (The unique weights that attain the origin bound).**

$$\left(\left(0 < n \land \sum_{k=0}^{n} a_{k} = 1\right) \land \operatorname{a}\left(0\right) = \frac{1}{n + 1}\right) \Rightarrow \left(\left(\forall y \in \mathbb{R},\; 0 \le \operatorname{A}\left(y\right)\right) \Leftrightarrow \left(\forall k \in \mathbb{N},\; \left(1 \le k \land k \le n\right) \Rightarrow a_{k} = \frac{2 \cdot \left(n + 1 - k\right)}{\left(n + 1\right)^{2}}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.common_lift_origin_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be positive and assume the weight sum is one and the origin weight is 1/(n+1). The cosine score is nonnegative at every phase exactly when a(k) equals 2(n+1-k)/(n+1)^2 for every k from 1 through n. Rescaling the positive-lag weights gives the existing sharp cosine floor. Its double-root argument gives uniqueness, and the phasor square gives nonnegativity. For two positive delays the full record therefore has weights 1/3, 4/9, 2/9.

**Theorem 1.7 (Eight exposures from the 64 ordered addresses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_address_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_address_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use each ordered pair of labels from zero through seven once. The absolute difference schedules the reading. From difference zero through seven, the counts are 8, 14, 12, 10, 8, 6, 4, and 2.

[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/zh/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L185) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/en/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L185) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1556)

**Theorem 1.8 (The eight-reading address schedule attains the sharp origin weight).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_schedule_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_schedule_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give each ordered address equal probability and place its mass at the reading indexed by the absolute difference. The exposure weights sum to one. The cosine score is nonnegative at every real phase, and the origin receives one eighth of the mass.

[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · [Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.common_lift_origin_equality`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.common_lift_origin_floor`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_address_counts`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.eight_exposure_schedule_attains`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.minimax_attaining_clock`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.one_or_two_singular`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangle_positive_square`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.triangular_minimax_weights`
- Dependency: [D5/S3/Zeros/Repulsion/FejerNearCollisionBound](../../../Zeros/Repulsion/FejerNearCollisionBound.md)
