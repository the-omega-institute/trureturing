# Decimal decade and significand

## Abstract

K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).

**Definition 1.1 (Half-open digit cell).**

$$\forall d \in \mathbb{N}, \forall j \in \mathbb{Z}, \operatorname{cell}\left(d, j\right) = \operatorname{Ico}\left(d \cdot 10^{j}, (d + 1) \cdot 10^{j}\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The endpoints are real, with the natural digit cast before addition, and the power has an integer exponent.

**Definition 1.2 (Union of digit cells).**

$$\forall d \in \mathbb{N}, \operatorname{digitSet}\left(d\right) = \operatorname{iUnion}\left((j : \mathbb{Z} \mapsto \operatorname{cell}\left(d, j\right))\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The union includes all integer decades.

**Definition 1.3 (Indicator of the digit set).**

$$\forall d \in \mathbb{N}, \forall z \in \mathbb{R}, \operatorname{weight}\left(d, z\right) = \operatorname{ite}\left(z \in \operatorname{digitSet}\left(d\right), 1, 0\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator takes real values zero and one.

**Definition 1.4 (Natural decade index).**

$$\forall N \in \mathbb{R}, K\left(N\right) = \lfloor \operatorname{Real.logb}\left(10, N\right)\rfloor_{\mathbb{N}}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.K` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural floor agrees with the integer floor when N is at least one.

**Definition 1.5 (Significand).**

$$\forall N \in \mathbb{R}, \operatorname{eta}\left(N\right) = \frac{N}{10^{K\left(N\right)}}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The notation eta denotes the real-valued Lean function η. The denominator uses a natural power.

**Definition 1.6 (Natural floor of the significand).**

$$\forall s \in \mathbb{R}, m\left(s\right) = \lfloor s\rfloor_{\mathbb{N}}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.m` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For nonnegative s this is the ordinary floor.

**Definition 1.7 (Fractional part used in the coefficient).**

$$\forall s \in \mathbb{R}, f\left(s\right) = s - m\left(s\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.f` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural floor is cast to the reals in the subtraction.

**Definition 1.8 (Length from the current decade).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, g\left(d, s\right) = \operatorname{ite}\left(d < m\left(s\right), 1, 0\right) + \operatorname{ite}\left(d = m\left(s\right), f\left(s\right), 0\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.g` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each conditional contributes zero when its digit comparison fails.

**Definition 1.9 (Complete-cell logarithmic coefficient).**

$$\forall d \in \mathbb{N}, A\left(d\right) = (d + 1) \cdot \log\left(d + 1\right) - d \cdot \log\left(d\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.A` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The digit and its successor are used as real numbers in the logarithms and products.

**Definition 1.10 (Partial-cell logarithmic coefficient).**

$$\forall s \in \mathbb{R}, B\left(s\right) = s \cdot \log\left(s\right) - m\left(s\right) \cdot \log\left(m\left(s\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.B` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The floor is cast to the reals in its product and logarithm.

**Definition 1.11 (Complete-decade coefficient).**

$$\forall d \in \mathbb{N}, \operatorname{cDigit}\left(d\right) = \frac{\frac{10}{9} - \frac{A\left(d\right)}{\log\left(10\right)}}{9}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cDigit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This coefficient depends only on the digit.

**Definition 1.12 (Zeroth-moment numerator).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, D\left(d, s\right) = \frac{1}{9} + g\left(d, s\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.D` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constant one ninth represents the complete earlier decades.

**Definition 1.13 (First-moment coefficient).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, E\left(d, s\right) = \frac{1}{9} + \operatorname{cDigit}\left(d\right) \cdot \log\left(10\right) + \operatorname{ite}\left(d < m\left(s\right), 1 - A\left(d\right), 0\right) + \operatorname{ite}\left(d = m\left(s\right), f\left(s\right) - B\left(s\right), 0\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.E` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two piecewise terms distinguish a complete cell in the current decade from the partial cell.

**Definition 1.14 (Leading coefficient).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, P\left(d, s\right) = \frac{1 + 9 \cdot \operatorname{ite}\left(d < m\left(s\right), 1, 0\right) + 9 \cdot \operatorname{ite}\left(d = m\left(s\right), f\left(s\right), 0\right)}{9 \cdot s}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.P` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominator is nine times the real significand.

**Definition 1.15 (Second coefficient).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, \phi\left(d, s\right) = \frac{P\left(d, s\right)}{\log\left(10\right)} \cdot (\frac{E\left(d, s\right)}{D\left(d, s\right)} - (1 - \log\left(s\right)))$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.Φ` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numerator of the leading factor is P. Division by log(10) converts to the decade scale.

**Definition 1.16 (End of the current digit interval).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, \operatorname{clippedEnd}\left(d, s\right) = \operatorname{max}\left(d, \operatorname{min}\left(d + 1, s\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.clippedEnd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The endpoint is a real number bounded between the real values of d and d plus one.

**Theorem 1.17 (Measurability of the digit set).**

$$\forall d \in \mathbb{N}, \operatorname{MeasurableSet}\left(\operatorname{digitSet}\left(d\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet_measurable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The digit set is a countable union of measurable half-open intervals.

**Theorem 1.18 (Measurability of the digit weight).**

$$\forall d \in \mathbb{N}, \operatorname{Measurable}\left(\operatorname{weight}\left(d\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_measurable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The measurable digit set carries the indicator of the constant function one.

**Theorem 1.19 (Nonnegativity of the digit weight).**

$$\forall d \in \mathbb{N}, \forall z \in \mathbb{R}, 0 \leq \operatorname{weight}\left(d, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indicator is zero or one at every real input.

**Theorem 1.20 (Upper bound on the digit weight).**

$$\forall d \in \mathbb{N}, \forall z \in \mathbb{R}, \operatorname{weight}\left(d, z\right) \leq 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound holds at every real input.

**Theorem 1.21 (Cutoff between successive powers of ten).**

$$\forall N \in \mathbb{R}, 1 \leq N \longrightarrow 10^{K\left(N\right)} \leq N \land N < 10^{K\left(N\right) + 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.pow_K_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower endpoint is included and the next power of ten is excluded.

**Theorem 1.22 (Digit cells lie in their decades).**

$$\forall d \in \mathbb{N}, \forall j \in \mathbb{Z}, 1 \leq d \land d \leq 9 \longrightarrow \operatorname{cell}\left(d, j\right) \subseteq \operatorname{Ico}\left(10^{j}, 10^{j + 1}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell_subset_decade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For digits one through nine the cell stays inside the half-open decade, including digit nine at its upper boundary.

**Theorem 1.23 (Digit cells are disjoint across decades).**

$$\forall d \in \mathbb{N}, 1 \leq d \land d \leq 9 \longrightarrow \forall i \in \mathbb{Z}, \forall j \in \mathbb{Z}, i \neq j \longrightarrow \operatorname{Disjoint}\left(\operatorname{cell}\left(d, i\right), \operatorname{cell}\left(d, j\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the pairwise disjointness of the family indexed by integer decades.

**Theorem 1.24 (Invariance under decimal scaling).**

$$\forall d \in \mathbb{N}, \forall k \in \mathbb{Z}, \forall x \in \mathbb{R}, 10^{k} \cdot x \in \operatorname{digitSet}\left(d\right) \Leftrightarrow x \in \operatorname{digitSet}\left(d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet_scale_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying by a positive integer power of ten, with negative exponents allowed, shifts the cell index by k.

**Theorem 1.25 (Leading coefficient as a quotient).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, P\left(d, s\right) = \frac{D\left(d, s\right)}{s}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.printed_P_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity uses Lean real division, which is total at zero.

**Theorem 1.26 (Clipped length of the current digit interval).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, 0 \leq s \longrightarrow g\left(d, s\right) = \operatorname{min}\left(1, \operatorname{max}\left(0, s - d\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.g_eq_clip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The comparison with the natural floor falls into the three cases below, at, and above the digit.

**Theorem 1.27 (End as start plus clipped length).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, 0 \leq s \longrightarrow \operatorname{clippedEnd}\left(d, s\right) = d + g\left(d, s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.clippedEnd_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The current cell starts at the real value of d. The length lies between zero and one.

**Theorem 1.28 (Integral on the current digit interval).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{R}, 0 \leq s \longrightarrow \int_{d}^{\operatorname{clippedEnd}\left(d, s\right)} \log\left(z\right) dz = \operatorname{ite}\left(d < m\left(s\right), A\left(d\right) - 1, 0\right) + \operatorname{ite}\left(d = m\left(s\right), B\left(s\right) - f\left(s\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.partial_log` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The completed cell contributes A(d) minus one, the partial cell contributes B(s) minus f(s), and an empty cell contributes zero.

**Theorem 1.29 (Decimal decade and significand).**

$$\forall N \in \mathbb{R}, 1 \leq N \longrightarrow 1 \leq \operatorname{eta}\left(N\right) < 10$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).

The leading-digit weight is the indicator of the union of the half-open intervals from d times 10 to the power j to (d+1) times the same power, for every integer j. Hyman's formulas use m equal to the floor of the significand and f equal to its fractional part. At an integral significand the current partial interval has length zero.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.A`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.B`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.D`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.E`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.K`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.P`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cDigit`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell_disjoint`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.cell_subset_decade`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.clippedEnd`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.clippedEnd_eq`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet_measurable`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.digitSet_scale_iff`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.f`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.g`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.g_eq_clip`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.m`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.partial_log`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.pow_K_bounds`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.printed_P_eq`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_le_one`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_measurable`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.weight_nonneg`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.Φ`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η_bounds`
