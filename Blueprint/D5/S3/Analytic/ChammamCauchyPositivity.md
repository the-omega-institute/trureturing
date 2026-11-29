# Attainment of the Cauchy positivity bounds

## Abstract

Equality in the low-moment positivity bounds for real Cauchy powers.

On printed page 9, Chammam asks “For which functionals is the bound of Theorem 3.1 attained?” Section 6 gives the Dirac powers and the symmetric two-point powers. The classifications below give necessity in both branches and include every asymmetric mean-zero two-point endpoint.

**Definition 1.1 (Normalized polynomial functionals).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.Functional`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.Functional` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The real linear maps on real polynomials whose value at one is one.

**Definition 1.2 (Evaluation of a normalized functional).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.functionalCoeFun`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.functionalCoeFun` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

A normalized functional acts on a polynomial by its underlying linear map.

**Definition 1.3 (Raw moments).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.moment`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.moment` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The moment of order n is the value at Xⁿ.

**Definition 1.4 (Ordinary formal moment series).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.series`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.series` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The coefficient of degree n is the raw moment of order n.

**Definition 1.5 (Dirac functional).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.dirac`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.dirac` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Evaluation at the specified real point.

**Definition 1.6 (Real Cauchy powers).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Substitute the exponent times the formal logarithm of the moment series into the formal exponential. The resulting coefficients are the moments of the power.

**Definition 1.7 (Positivity on polynomial squares).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.Positive`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.Positive` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Every real polynomial square has nonnegative value, with zero allowed.

**Definition 1.8 (Feasible exponents).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.Ip`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.Ip` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The set of nonnegative real exponents for which the Cauchy power is positive.

**Definition 1.9 (Positivity index).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.J`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.J` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The supremum of the feasible exponents in the extended reals.

**Definition 1.10 (Printed bound for nonzero mean).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.bound1`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.bound1` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Twice the second moment divided by the first moment squared, minus one.

**Definition 1.11 (Printed bound for zero mean and positive second moment).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.bound2`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.bound2` (`✓ std3`).

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Twice the fourth moment divided by the second moment squared, minus one, minus twice the third moment squared divided by the second moment cubed.

**Definition 1.12 (Mean-zero two-point functional).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint`

*Formalization.* `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

For b > 0, take the roots r₊ and r₋ of X² − aX − b, given by (a ± √(a² + 4b))/2. The masses at r₊ and r₋ are respectively −r₋/(r₊ − r₋) and r₊/(r₊ − r₋). Both masses are positive, they sum to one, and their weighted mean is zero.

**Theorem 1.13 (Moment series of a real Cauchy power).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.series_cauchyPower`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.series_cauchyPower` (`✓ std3`). ∎

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Lemma 2.3 identifies the Cauchy power of any normalized functional at any real exponent with the stated formal substitution.

**Theorem 1.14 (Composition multiplies arbitrary real exponents).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The substituted logarithm and exponential cancel by their formal inverse laws. Scaling the resulting logarithm twice multiplies the two scalars.

**Theorem 1.15 (Continuity in the exponent).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.continuous_moment_power`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.continuous_moment_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

In degree n only the first n + 1 terms of the formal exponential contribute. The result is a polynomial of degree at most n in the exponent.

**Theorem 1.16 (A finite supremum is attained).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.mem_Ip_of_isLUB`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.mem_Ip_of_isLUB` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Each polynomial square imposes one closed inequality on the exponent. The intersection with the nonnegative reals is closed and contains zero. A real least upper bound belongs to this set.

**Theorem 1.17 (Rational moment series of the two-point functional).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.series_twoPoint`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.series_twoPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The roots give the recurrence uₙ₊₂ = a uₙ₊₁ + b uₙ with u₀ = 1 and u₁ = 0. Its series is (1 − at)/(1 − at − bt²).

**Theorem 1.18 (Parameters of Dirac powers).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.dirac_power_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.dirac_power_parameters` (`✓ std3`). ∎

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

A nonzero Dirac raised to a positive exponent α gives an attaining functional. The exponent is recovered as the reciprocal of the first bound B₁, and the Dirac point is B₁ times the first moment.

**Theorem 1.19 (Complete equality classification for nonzero mean).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound1_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound1_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Write s = B₁ > 0. At the attained supremum the square of X − s m₁ has value zero. A positive functional that kills q² kills every p q, by varying the real scalar in (p + t q)². The moments of the endpoint therefore satisfy the first-order recurrence of evaluation at s m₁. Taking its Cauchy power with exponent 1/s recovers the original functional.

**Theorem 1.20 (Parameters of two-point powers).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint_power_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint_power_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Every positive power of the stated mean-zero two-point functional attains the second bound B₂. Recover α = 1/B₂, a = m₃/m₂, and b = B₂ m₂ from the moments of the power.

**Theorem 1.21 (Complete equality classification for zero mean).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound2_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound2_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Write s = B₂ > 0. The endpoint kills the square of X² − (m₃/m₂)X − s m₂. Applying the zero-square implication gives the second-order recurrence with initial values 1 and 0 shared by the two-point functional. Taking its Cauchy power with exponent 1/s recovers the original functional.

**Theorem 1.22 (Corrected first bound).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.bound1_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.bound1_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Each positive feasible exponent is at most B₁ by the linear square certificate. The uniform bound is max(0, B₁). For B₁ ≤ 0 only zero is feasible, and literal equality with B₁ holds exactly when B₁ = 0.

**Theorem 1.23 (Corrected second bound).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.bound2_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.bound2_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Each positive feasible exponent is at most B₂ by the quadratic square certificate. The uniform bound is max(0, B₂). For B₂ ≤ 0 only zero is feasible, and literal equality with B₂ holds exactly when B₂ = 0.

**Theorem 1.24 (Zero index in the remaining branch).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.centered_nonpositive_second`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.centered_nonpositive_second` (`✓ std3`). ∎

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

Theorem 3.1(c) gives only exponent zero when the first moment vanishes, the second is nonpositive, and the functional differs from evaluation at zero.

**Theorem 1.25 (Infinite index of evaluation at zero).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.dirac_zero_index`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.dirac_zero_index` (`✓ std3`). ∎

*Citation.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The origin Dirac is fixed by every real Cauchy power. Its feasible set is the entire nonnegative ray, as in the introduction.

**Theorem 1.26 (Attainment in both branches with canonical parameters).**

Lean statement: `D5/S3/Analytic/ChammamCauchyPositivity.result`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamCauchyPositivity.result` (`✓ std3`). ∎

*Resolves.* `Problems/chammam-2026-cauchy-positivity-attainment` (proved) by `D5/S3/Analytic/ChammamCauchyPositivity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chammam-2026-cauchy-positivity-attainment","declaration_gid":"D5/S3/Analytic/ChammamCauchyPositivity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

In each branch, equality with the printed bound holds when the bound is zero or when it is positive and the functional is the indicated power. The positive case uses the parameters recovered directly from the original raw moments.

## References

- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.Functional`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.Ip`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.J`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.Positive`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound1_iff`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.attains_bound2_iff`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.bound1`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.bound1_boundary`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.bound2`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.bound2_boundary`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.cauchyPower_mul`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.centered_nonpositive_second`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.continuous_moment_power`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.dirac`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.dirac_power_parameters`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.dirac_zero_index`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.functionalCoeFun`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.mem_Ip_of_isLUB`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.moment`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.result`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.series`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.series_cauchyPower`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.series_twoPoint`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint`
- Truth anchor: `D5/S3/Analytic/ChammamCauchyPositivity.twoPoint_power_parameters`
