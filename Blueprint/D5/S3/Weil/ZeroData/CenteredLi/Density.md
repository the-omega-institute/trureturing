# Fourier densities for head and tail heights

## Abstract

The Cayley substitution preserves exact Fourier integrals and weighted square energies.

**Definition 1.1 (AngleHeight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real x, the inverse height coordinate is t(x)=1/(2 tan(x/2)).

**Theorem 1.2 (Measurable angleHeight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_angleHeight`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_angleHeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse height coordinate is measurable on the real line.

**Theorem 1.3 (AngleHeight pos).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse height coordinate is positive for every x strictly between zero and pi.

**Theorem 1.4 (AngleHeight theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive height t, applying the inverse coordinate to theta(t) returns t.

**Theorem 1.5 (Theta angleHeight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_angleHeight`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_angleHeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For x strictly between zero and pi, the Cayley angle of the inverse height is x.

**Theorem 1.6 (Theta image Ioi).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioi`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0, theta maps the strict height tail (U,infinity) exactly onto the open interval (0,theta(U)).

**Definition 1.7 (TailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex amplitude W, real U and real x, the tail density is D(t(x)) times W(t(x)) on (0,theta(U)), and zero outside that open interval.

**Theorem 1.8 (Measurable tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every measurable complex amplitude W and real cutoff U, its tail angle density is measurable.

**Theorem 1.9 (TailAngleDensity theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and t>U, the tail angle density at theta(t) equals D(t) times W(t), for every complex amplitude W.

**Theorem 1.10 (Integral tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0, every natural n and every complex amplitude W, the integral over (0,theta(U)) of its tail density times exp(i n x) equals the integral over (U,infinity) of W(t) q(t) to the nth power.

**Theorem 1.11 (Integral sq tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_sq_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_sq_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and every complex amplitude W, the squared norm integral of its tail density over (0,theta(U)) equals the integral over (U,infinity) of D(t) times the squared norm of W(t).

**Theorem 1.12 (Integrable sq tailAngleDensity iff).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.integrable_sq_tailAngleDensity_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.integrable_sq_tailAngleDensity_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and every complex amplitude W, the squared tail density is integrable on (0,theta(U)) if and only if D(t) times the squared norm of W(t) is integrable on (U,infinity).

**Theorem 1.13 (Theta image Ioo).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioo`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0, theta maps (0,U) exactly onto (theta(U),pi).

**Theorem 1.14 (Integral angle head).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_angle_head`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_angle_head` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0, every natural n and every complex amplitude W, the integral over (theta(U),pi) of D(t(x))W(t(x))exp(i n x) equals the integral over (0,U) of W(t)q(t) to the nth power.

**Theorem 1.15 (TailAngleDensity eq zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tail density vanishes at every point outside its open support (0,theta(U)), including its two endpoints, for all complex W and real U.

**Theorem 1.16 (IntervalIntegral tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and every natural n, integration of the tail density times exp(i n x) over the complete interval from -pi to pi equals the strict height-tail integral of W(t)q(t) to the nth power. W is any complex amplitude.

**Theorem 1.17 (IntervalIntegral sq tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and any complex amplitude W, the squared norm integral of its tail density over the interval from -pi to pi equals the weighted squared norm integral over the strict height tail.

**Theorem 1.18 (MemLp tailAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_tailAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_tailAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If U>0, W is measurable and D(t) times the squared norm of W(t) is integrable above U, then its tail angle density belongs to L2 on (-pi,pi].

**Definition 1.19 (HeadAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex amplitude W and real U, the head density is D(t(x))W(t(x)) on (theta(U),pi), and zero outside that open interval.

**Theorem 1.20 (Measurable headAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_headAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_headAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every measurable complex amplitude W and real U, its head angle density is measurable.

**Theorem 1.21 (HeadAngleDensity theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0<t<U, the head angle density at theta(t) equals D(t)W(t), for every complex amplitude W.

**Theorem 1.22 (IntervalIntegral headAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_headAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_headAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and every natural n, the Fourier integral of the head angle density over the interval from -pi to pi equals the height integral of W(t)q(t) to the nth power over (0,U).

**Theorem 1.23 (IntervalIntegral sq headAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_headAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_headAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For U>0 and every complex amplitude W, the squared norm integral of its head density over the interval from -pi to pi equals the integral over (0,U) of D(t) times the squared norm of W(t).

**Theorem 1.24 (MemLp headAngleDensity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_headAngleDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_headAngleDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If U>0, W is measurable and D(t) times the squared norm of W(t) is integrable on (0,U), then its head angle density belongs to L2 on (-pi,pi].

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_pos`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.angleHeight_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.headAngleDensity_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.integrable_sq_tailAngleDensity_iff`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_angle_head`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_sq_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.integral_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_headAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_headAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_sq_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.intervalIntegral_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_angleHeight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_headAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.measurable_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_headAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.memLp_tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_eq_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.tailAngleDensity_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_angleHeight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioi`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Density.theta_image_Ioo`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Angle](Angle.md)
