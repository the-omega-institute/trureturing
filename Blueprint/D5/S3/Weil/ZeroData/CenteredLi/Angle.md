# The Cayley angle and paired kernel

## Abstract

Cayley coordinates turn paired zero kernels into finite trigonometric polynomials.

**Definition 1.1 (CayleyDenom).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every real height t, D(t)=t squared plus one quarter.

**Definition 1.2 (Theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every real height t, theta(t)=pi-2 arctan(2t).

**Theorem 1.3 (CayleyDenom pos).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D(t) is strictly positive for every real t.

**Theorem 1.4 (Theta eq arctan inv).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_eq_arctan_inv`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_eq_arctan_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive t, theta(t)=2 arctan(1/(2t)).

**Theorem 1.5 (Theta pos).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angle theta(t) is positive for every real t.

**Theorem 1.6 (Theta lt pi).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_lt_pi`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_lt_pi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive t, theta(t) is strictly less than pi.

**Theorem 1.7 (Theta le inv).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_le_inv`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_le_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive t, theta(t)<=1/t.

**Theorem 1.8 (Theta strictAnti).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_strictAnti`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_strictAnti` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angle is strictly decreasing on the entire real line.

**Theorem 1.9 (HasDerivAt theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real t the angle has derivative -1/D(t).

**Theorem 1.10 (Q re).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_re`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_re` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, the real part of q(t) is (4t squared-1)/(4t squared+1).

**Theorem 1.11 (Q im).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_im`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_im` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, the imaginary part of q(t) is 4t/(4t squared+1).

**Theorem 1.12 (Q eq exp theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_eq_exp_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_eq_exp_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, q(t)=exp(i theta(t)).

**Theorem 1.13 (Q pow eq exp theta).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_eq_exp_theta`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_eq_exp_theta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t and natural n, q(t) to the nth power equals exp(i n theta(t)).

**Theorem 1.14 (Norm q).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_q`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cayley frequency has unit complex norm for every real t.

**Theorem 1.15 (A denominator ne zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.a_denominator_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.a_denominator_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex number one half plus i times t is nonzero for every real t.

**Theorem 1.16 (HasDerivAt a).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_a`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_a` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real t, the amplitude a has derivative -i times a(t)^2.

**Theorem 1.17 (Norm a sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, the squared norm of a(t) equals 1/D(t).

**Theorem 1.18 (Norm a).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, the norm of a(t) equals 1/sqrt(D(t)).

**Theorem 1.19 (Abs kernel le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.abs_kernel_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.abs_kernel_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, the absolute paired kernel is at most 2/sqrt(D(t)).

**Theorem 1.20 (CayleyDenom mul a).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, D(t) a(t)=one half minus i times t.

**Theorem 1.21 (CayleyDenom mul a sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, D(t) times a(t)^2=-q(t).

**Theorem 1.22 (Q pow re).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_re`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_re` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t and natural n, the real part of q(t) to the nth power equals cos(n theta(t)).

**Theorem 1.23 (CayleyDenom mul kernel).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, D(t) K(n,t)=1+2 sum_(k<n) cos((k+1)theta(t)).

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.a_denominator_ne_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.abs_kernel_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_a_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_mul_kernel`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.cayleyDenom_pos`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_a`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.hasDerivAt_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_a_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.norm_q`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_eq_exp_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_im`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_eq_exp_theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_pow_re`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.q_re`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_eq_arctan_inv`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_le_inv`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_lt_pi`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_pos`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Angle.theta_strictAnti`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
