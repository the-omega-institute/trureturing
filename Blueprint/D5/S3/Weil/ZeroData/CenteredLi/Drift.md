# The exact smooth Li drift

## Abstract

Finite trigonometric integrals evaluate the full smooth contribution in harmonic numbers.

**Definition 1.1 (AngularLogCot).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real x, the angular logarithm is log(cos(x/2))-log(sin(x/2)). On (0,pi) this is log(cot(x/2)); the definition uses the total real logarithm at other points.

**Definition 1.2 (SineQuotient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.sineQuotient`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Drift.sineQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural k and real x, the sine quotient is the finite cosine sum over j<k of cos((2j+1-k)x), with its integer frequency retaining negative values.

**Definition 1.3 (AngularDirichlet).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularDirichlet`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularDirichlet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural n and real x, the angular Dirichlet polynomial is 1+2 sum_(k<n)cos((k+1)x).

**Theorem 1.4 (Sin mul sineQuotient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.sin_mul_sineQuotient`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.sin_mul_sineQuotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k and real x, sin(x) times the finite sine quotient equals sin(kx), including k=0 and the zeros of sin(x).

**Theorem 1.5 (Continuous sineQuotient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sineQuotient`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sineQuotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k the finite sine quotient is continuous on the whole real line.

**Theorem 1.6 (Integral cos integer).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_cos_integer`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_cos_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer m, the integral from zero to pi of cos(mx) is pi when m=0, and zero otherwise.

**Theorem 1.7 (Integral sineQuotient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_sineQuotient`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_sineQuotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k, the integral from zero to pi of the sine quotient is pi when k is odd, and zero otherwise.

**Theorem 1.8 (AngularLogCot intervalIntegrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_intervalIntegrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_intervalIntegrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angular logarithm is interval integrable between every pair of real endpoints.

**Theorem 1.9 (AngularLogCot hasDerivAt).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real x strictly between zero and pi, the angular logarithm has derivative -1/sin(x).

**Theorem 1.10 (Continuous sin mul angularLogCot).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_mul_angularLogCot`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_mul_angularLogCot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The function sin(x) times the angular logarithm is continuous on the entire real line.

**Theorem 1.11 (Continuous sin nat mul angularLogCot).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_nat_mul_angularLogCot`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_nat_mul_angularLogCot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k, sin(kx) times the angular logarithm is continuous on the entire real line.

**Theorem 1.12 (Integral angularLogCot).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral from zero to pi of the angular logarithm is zero.

**Theorem 1.13 (Integral angularLogCot cos).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot_cos`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot_cos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural k, the integral from zero to pi of the angular logarithm times cos(kx) is pi/k when k is odd, and zero otherwise.

**Theorem 1.14 (Odd reciprocal sum).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.odd_reciprocal_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.odd_reciprocal_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the sum of reciprocals 1/(k+1) over k<n with k+1 odd equals H(n)-H(floor(n/2))/2.

**Theorem 1.15 (Continuous angularDirichlet).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_angularDirichlet`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_angularDirichlet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n the angular Dirichlet polynomial is continuous on the real line.

**Theorem 1.16 (Integral angularDirichlet).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n the integral from zero to pi of the angular Dirichlet polynomial is pi.

**Theorem 1.17 (Integral angularDirichlet mul logCot).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet_mul_logCot`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet_mul_logCot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the integral from zero to pi of the angular Dirichlet polynomial times the angular logarithm is 2 pi times (H(n)-H(floor(n/2))/2).

**Theorem 1.18 (Angular smooth drift).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angular_smooth_drift`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.angular_smooth_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, one divided by 2 pi times the integral from zero to pi of the angular Dirichlet polynomial times (angularLogCot(x)-log(4 pi)) equals H(n)-H(floor(n/2))/2-log(4 pi)/2.

**Theorem 1.19 (MainDensity angleHeight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_angleHeight`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_angleHeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every x strictly between zero and pi, mainDensity(angleHeight(x))=(angularLogCot(x)-log(4 pi))/(2 pi).

**Theorem 1.20 (MainDensity theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every t>0, mainDensity(t)=(angularLogCot(theta(t))-log(4 pi))/(2 pi).

**Theorem 1.21 (Theta image positive).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.theta_image_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.theta_image_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cayley angle maps the positive real heights exactly onto the open interval (0,pi).

**Definition 1.22 (AngularSmooth).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural n and real x, the smooth angular integrand is the angular Dirichlet polynomial times (angularLogCot(x)-log(4 pi)), divided by 2 pi.

**Theorem 1.23 (AngularSmooth intervalIntegrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_intervalIntegrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_intervalIntegrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n the smooth angular integrand is interval integrable from zero to pi.

**Theorem 1.24 (AngularSmooth pullback).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n and t>0, the absolute derivative of the Cayley angle times angularSmooth(n,theta(t)) equals K(n,t)mainDensity(t).

**Theorem 1.25 (Smooth full integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.smooth_full_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.smooth_full_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, K(n,t)mainDensity(t) is integrable on the positive real heights.

**Theorem 1.26 (Integral smooth full).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_smooth_full`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_smooth_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the integral over t>0 of K(n,t)mainDensity(t) equals H(n)-H(floor(n/2))/2-log(4 pi)/2.

**Theorem 1.27 (SmoothHead tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Drift.smoothHead_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Drift.smoothHead_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every fixed natural n, the finite smooth head J(V,n) tends to H(n)-H(floor(n/2))/2-log(4 pi)/2 as the real cutoff V tends to infinity.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularDirichlet`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_hasDerivAt`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularLogCot_intervalIntegrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_intervalIntegrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angularSmooth_pullback`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.angular_smooth_drift`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_angularDirichlet`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_mul_angularLogCot`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sin_nat_mul_angularLogCot`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.continuous_sineQuotient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularDirichlet_mul_logCot`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_angularLogCot_cos`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_cos_integer`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_sineQuotient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.integral_smooth_full`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_angleHeight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.mainDensity_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.odd_reciprocal_sum`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.sin_mul_sineQuotient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.sineQuotient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.smoothHead_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.smooth_full_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Drift.theta_image_positive`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Density](Density.md)
