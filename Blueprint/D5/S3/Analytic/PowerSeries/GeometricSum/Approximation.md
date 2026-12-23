# Signed approximation of geometric counts

## Abstract

Signed approximation of geometric counts.

**Definition 1.1 (Real power series).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.Series`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.Series` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The coefficient at a natural count is a real mass. Products use the Cauchy convolution on natural counts.

**Definition 1.2 (Geometric series).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The coefficient at n is y raised to n.

**Definition 1.3 (Geometric count law).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The mass at n is (1-y)y^n for counts n starting at zero.

**Definition 1.4 (Sum of independent geometric counts).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The finite product of the geometric-law series over Fin c is convolution of the count masses.

**Definition 1.5 (Negative-binomial count law).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

Raise the geometric count law with continuation probability w to the cth power. At positive shape c its nth coefficient is choose(n+c-1,n)(1-w)^c w^n.

**Definition 1.6 (Shift by two counts).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

Multiply the series for shape c+2 by X squared. The masses at zero and one are zero and the mass at n+2 is the nth coefficient of the unshifted series.

**Definition 1.7 (Arithmetic continuation probability).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The sum of the continuation probabilities divided by c. The bounds use positive c.

**Definition 1.8 (Absolute spread moment).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.spread`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.spread` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

S_r is the sum over Fin c of abs(y_j-w) raised to the natural power r.

**Definition 1.9 (Total signed mass).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mass`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The unordered sum of real coefficients over the natural counts.

**Definition 1.10 (Absolute summability).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.absolutelySummable`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.absolutelySummable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The sequence of absolute coefficient values is summable.

**Definition 1.11 (Signed total variation).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The sum of absolute coefficient differences divided by two.

**Definition 1.12 (Signed shifted negative-binomial correction).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

Write P for nb(c,w) and T for shiftedNB(c,w). The correction is S_2(T-P)/(2(1-w)^2).

**Theorem 1.13 (Scaling geometric coefficients).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom_eq_rescale`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom_eq_rescale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For any real y, the geometric series is the rescaling of the all-ones series by y.

**Theorem 1.14 (Normalization of a geometric law).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For 0 <= y < 1 the coefficients are absolutely summable, have total mass one, and are nonnegative at every natural index.

**Theorem 1.15 (Normalization of the independent sum).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For every c and all continuation probabilities in [0,1), the convolution coefficients are absolutely summable, have mass one, and are nonnegative.

**Theorem 1.16 (Normalization of the negative binomial).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For every natural c and 0 <= w < 1 the coefficients are absolutely summable, have mass one, and are nonnegative.

**Theorem 1.17 (Normalization after the shift).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For every natural c and 0 <= w < 1 the shifted coefficients are absolutely summable, have mass one, and are nonnegative.

**Theorem 1.18 (Nonnegative arithmetic mean).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

A finite family of nonnegative real entries has a nonnegative arithmetic mean.

**Theorem 1.19 (Convergence of the signed sum).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.summable_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.summable_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

Absolute summability implies summability of the coefficient sequence.

**Theorem 1.20 (Subtracting signed series).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.abs_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.abs_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The difference of two absolutely summable series is absolutely summable.

**Theorem 1.21 (Triangle inequality).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For three absolutely summable series the direct distance is bounded by the sum of the two distances through the middle series.

**Theorem 1.22 (Symmetry of the distance).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The signed total-variation expression is invariant under interchange of the series.

**Theorem 1.23 (Upper bound on the mean).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For a nonempty family, every common upper bound on the entries also bounds the arithmetic mean.

**Definition 1.24 (Greatest continuation probability).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.maximum`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.maximum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For a nonempty family, the maximum is the largest value attained by a member of Fin c.

**Theorem 1.25 (Attainment of the maximum).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.max_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.max_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For positive c there is a member of Fin c whose entry equals the maximum.

**Theorem 1.26 (Each entry is below the maximum).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.le_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.le_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For positive c every entry is at most the maximum.

**Definition 1.27 (The cubic and quartic remainder).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.sharperBound`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.sharperBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

Write M for the greatest continuation probability. The bound is S_3/(3(1-M)^3) plus S_2^2/(4(1-M)^4).

**Theorem 1.28 (Normalization of the signed approximation).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For arithmetic w in [0,1), P plus the correction is absolutely summable, the correction has mass zero, and P plus the correction has mass one.

**Theorem 1.29 (Size of the correction).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

The distance between P plus the correction and P equals S_2/(2(1-w)^2) times the distance between T and P.

**Theorem 1.30 (Uniform and sharper signed bounds).**

$$\forall c \in \operatorname{PositiveNat}\left(1\right),\; \forall y \in \operatorname{ContinuationVectors}\left(c\right),\; \operatorname{dTV}\left(\operatorname{countLaw}\left(y\right), \operatorname{NB}\left(c, \operatorname{mean}\left(y\right)\right) + \operatorname{correction}\left(y\right)\right) \le \operatorname{min}\left(\frac{9 \cdot \operatorname{spread}\left(y, 2\right)}{2 \cdot \left(1 - \operatorname{mean}\left(y\right)\right)^{2}}, \operatorname{B}\left(y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* P. Vellaisamy and N. S. Upadhye (2009). *Compound Negative Binomial Approximations for Sums of Random Variables*. URL: <https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf>.

*Commentary.*

For c >= 1 and every continuation vector in [0,1), the signed distance is bounded by both 9 S_2/(2(1-w)^2) and the cubic and quartic remainder. The underlying expansion through the Jensen-positive exponent and the ordinary arithmetic-target bound also occur in Vellaisamy–Upadhye, equations (2.9)–(2.11) and Theorem 2.2. The coefficient proof here uses the derivative of the normalized quotient to obtain the quadratic truncation error before applying Taylor and convolution bounds.

## References

- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.Series`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.abs_sub`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.absolutelySummable`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_bounds`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_mass`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.correction_tv`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.countLaw_probability`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geomLaw_probability`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.geom_eq_rescale`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.le_maximum`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mass`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.max_attained`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.maximum`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_le`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.mean_nonneg`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.nb_probability`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.sharperBound`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.shiftedNB_probability`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.spread`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.summable_coeff`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_symm`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.tv_triangle`
