# The Hausdorff moment theorem on [-1, 1]

## Abstract

A real sequence m is the moment sequence of a finite measure carried by [-1, 1] exactly when the functional sending X^k to m_k is nonnegative on every (1 + X)^(N-s) (1 - X)^s; the measure is unique, and it is a probability measure exactly when m_0 = 1.

**Definition 1.1 (Weights of a sequence).**

$$w_{m}(N,s) = \sum_{i \le N - s} \sum_{j \le s} \operatorname{choose}(N - s,i) \operatorname{choose}(s,j) (-1)^{j} m_{i + j}$$

*Formalization.* `D5/S3/Analysis/HausdorffMomentInterval.momentWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real sequence m_0, m_1, ... and natural numbers N and s the weight w_m(N, s) is obtained from the polynomial (1 + q)^(N-s) (1 - q)^s by expanding it in powers of q and replacing every q^k by m_k. The difference N - s is taken in the natural numbers; the theorems below use the weights with s <= N. For N = 2 the three weights are m_0 + 2 m_1 + m_2, m_0 - m_2 and m_0 - 2 m_1 + m_2.

Checked by hand and not part of the formal statement: for the sequence 1, 0, 0, 0, ... every weight is 1. For the sequence 1, 0, 1, 0, 1, ... and N >= 1 the weights at s = 0 and s = N are 2^(N-1) and all others are 0.

**Definition 1.2 (Moment functional).**

$$L_{m}:\mathbb{R}[X] \to \mathbb{R},\quad L_{m}(p) = \sum_{k} p_{k} m_{k}$$

*Formalization.* `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The real linear functional L_m on real polynomials takes the polynomial with the coefficients p_k to the finite sum of the numbers p_k m_k. For the moments of a finite measure carried by [-1, 1] it is integration against the measure, as shown below.

**Theorem 1.3 (Value at a monomial with a coefficient).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall c \in \mathbb{R},\ \forall k \in \mathbb{N}, \ L_{m}(c X^{k}) = c m_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_C_mul_X_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The functional takes c X^k to c m_k. Together with linearity this determines it.

**Theorem 1.4 (Value at a power).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall k \in \mathbb{N}, \ L_{m}(X^{k}) = m_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_X_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The functional takes X^k to m_k, the case c = 1 of the preceding statement.

**Theorem 1.5 (The weights are values of the moment functional).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N, s \in \mathbb{N},\ w_{m}(N,s) = L_{m}((1 + X)^{N - s} (1 - X)^{s})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_eq_momentFunctional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand (1 + X)^(N-s) and (1 - X)^s by the binomial theorem, multiply out and apply the functional term by term. All identities between the weights below are images of polynomial identities under L_m.

**Theorem 1.6 (The first weight).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ w_{m}(0,0) = m_{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_zero_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N = s = 0 the polynomial is 1 and the weight is m_0. So m_0 >= 0 is one of the conditions of the moment theorem.

**Theorem 1.7 (Scaling the sequence).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall c \in \mathbb{R},\ \forall N, s \in \mathbb{N},\ w_{cm}(N,s) = c w_{m}(N,s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_const_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here c m is the sequence with the terms c m_k. The weights are linear in the sequence. The proof of existence uses this to divide a sequence with m_0 > 0 by m_0.

**Theorem 1.8 (Total mass of a level).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N \in \mathbb{N},\ \sum_{s \le N} \operatorname{choose}(N,s) w_{m}(N,s) = 2^{N} m_{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.sum_choose_mul_momentWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the functional to the binomial expansion of ((1 + X) + (1 - X))^N = 2^N. The identity holds for every real sequence, with weights of any sign.

**Definition 1.9 (Discrete approximating measures).**

$$\alpha_{m,N} = \sum_{s \le N} \operatorname{ofReal}(\frac{\operatorname{choose}(N,s) w_{m}(N,s)}{2^{N}}) \delta_{1 - \frac{2s}{N}}$$

*Formalization.* `D5/S3/Analysis/HausdorffMomentInterval.approximant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The measure alpha_(m,N) puts the mass choose(N, s) w_m(N, s)/2^N at the point 1 - 2s/N for s = 0, ..., N; delta_x is the unit point mass at x, and ofReal replaces a negative number by 0. For N = 0 the quotient 2s/N is 0 by the convention for division by zero, and the measure is the mass m_0 at the point 1 when m_0 >= 0.

Checked by hand and not part of the formal statement: for the sequence 1, 0, 1, 0, 1, ... and N >= 1 the measure has mass 1/2 at 1 and 1/2 at -1. For the sequence 1, 0, 0, 0, ... it is the law of the mean of N independent fair signs, which concentrates at 0 as N grows.

**Theorem 1.10 (The approximating measures are finite).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N \in \mathbb{N},\ \alpha_{m,N}(\mathbb{R}) < \infty$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.isFiniteMeasure_approximant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The measure is a finite sum of finite point masses. No sign condition is needed.

**Theorem 1.11 (The approximating measures are carried by [-1, 1]).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N \in \mathbb{N},\ \alpha_{m,N}(\mathbb{R} \setminus [-1, 1]) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.ae_mem_Icc_approximant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For s <= N the point 1 - 2s/N lies in [-1, 1]. In the displays a measure is carried by [-1, 1] when the complement of the interval has measure zero; this is how the Lean statement that almost every q lies in [-1, 1] is written out.

**Theorem 1.12 (Moments of the approximating measures).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s)) \implies\ \forall N, k \in \mathbb{N},\ \int q^{k} d\alpha_{m,N}(q) = \sum_{s \le N} \frac{\operatorname{choose}(N,s) w_{m}(N,s)}{2^{N}} (1 - \frac{2s}{N})^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.integral_pow_approximant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral against a finite sum of point masses is the sum of the values times the masses. Nonnegative weights are needed because ofReal replaces negative masses by zero.

**Theorem 1.13 (Total mass of the approximating measures).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s)) \implies\ \forall N \in \mathbb{N},\ \operatorname{toReal}(\alpha_{m,N}(\mathbb{R})) = m_{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.approximant_real_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the moment formula for k = 0 together with the total mass of a level. In particular all approximating measures of a sequence with m_0 = 1 and nonnegative weights are probability measures.

**Theorem 1.14 (The moments of the approximating measures converge).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s)) \implies\ \forall k \in \mathbb{N}, \ \lim_{N \to \infty} \int q^{k} d\alpha_{m,N}(q) = m_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.tendsto_integral_pow_approximant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The k-th moment of alpha_(m,N) is L_m(B_(N,k)) for the polynomial B_(N,k), the sum over s <= N of choose(N, s) 2^(-N) (1 - 2s/N)^k (1 + X)^(N-s) (1 - X)^s. One has B_(N,0) = 1, and for N >= 1 B_(N,k+1) = X B_(N,k) + N^(-1) (1 - X^2) B_(N,k)', because (1 - X^2) times the derivative of (1 + X)^(N-s) (1 - X)^s is N (1 - 2s/N - X) times this product.

By induction on k, every linear functional on polynomials takes B_(N,k) to a sequence in N that converges to its value at X^k: the term with the factor N^(-1) is N^(-1) times a convergent sequence. No bound on m is used. For k = 2 the recursion gives the moment (1 - 1/N) m_2 + m_0/N.

**Theorem 1.15 (The moment functional of a measure is integration).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}) \implies\ \forall p \in \mathbb{R}[X],\ L_{m}(p) = \int p(q) d\mu(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If m is the moment sequence of a finite measure carried by [-1, 1], the functional and the integral agree on every power, and both are linear. Finiteness and the support condition make every polynomial integrable.

**Theorem 1.16 (The weights of a measure as integrals).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}) \implies\ \forall N, s \in \mathbb{N},\ w_{m}(N,s) = \int (1 + q)^{N - s} (1 - q)^{s} d\mu(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the moments of a finite measure carried by [-1, 1] the weight w_m(N, s) is the integral of (1 + q)^(N-s) (1 - q)^s.

**Theorem 1.17 (The weights of a measure are nonnegative).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}) \implies\ \forall N, s \in \mathbb{N},\ 0 \le w_{m}(N,s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_nonneg` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

On [-1, 1] both 1 + q and 1 - q are nonnegative. The support condition cannot be dropped: the point mass at 2 has m_0 = 1 and m_2 = 4, so its weight at N = 2, s = 1 is m_0 - m_2 = -3. This example is checked by hand and not part of the formal statement.

**Theorem 1.18 (The moments determine the measure).**

$$\forall \mu, \nu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \nu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \nu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = \int q^{k} d\nu(q)) \implies \mu = \nu$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.measure_eq_of_moments_eq` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

Two finite measures carried by [-1, 1] with the same moments give the same integral to every polynomial. By the Weierstrass theorem a bounded continuous function f is within any epsilon > 0 of a polynomial uniformly on [-1, 1], so the integrals of f differ by at most epsilon times the sum of the two total masses. Hence they are equal, and a finite measure on the real line is determined by the integrals of the bounded continuous functions.

**Theorem 1.19 (Nonnegative weights come from a measure).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s)) \implies\ \exists \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) < \infty \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.exists_measure_of_momentWeight_nonneg` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

Let m_0 = 1 first. The measures alpha_(m,N) are then probability measures on the compact interval [-1, 1]. The probability measures on a compact metric space form a compact space for weak convergence, so a limit along an ultrafilter exists. Each power q^k is continuous and bounded on the interval, so the moments pass to the limit, and by the convergence of the moments the limit has the moments m_k.

If m_0 > 0, apply this to the sequence m_k/m_0 and multiply the measure by m_0. If m_0 = 0, every alpha_(m,N) has total mass zero, so all its moments vanish, hence m = 0 and the zero measure has these moments.

**Theorem 1.20 (Moment sequences on [-1, 1]).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\exists \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) < \infty \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}))\ \iff (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.exists_measure_iff_momentWeight_nonneg` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

A real sequence is the moment sequence of a finite measure carried by [-1, 1] exactly when w_m(N, s) >= 0 for all s <= N. The statement is Hausdorff's and is cited here from his paper of 1923. It is often given for the interval [0, 1] and the polynomials t^(N-s) (1 - t)^s; the substitution q = 2t - 1 turns these into 2^(-N) (1 + q)^(N-s) (1 - q)^s.

Only the statement of the criterion and the uniqueness of the measure are taken from the source. The Lean proof is the repository's own and not a transcription: existence uses the discrete measures alpha_(m,N) and weak compactness, uniqueness uses polynomial approximation.

Examples checked by hand and not part of the formal statement. The sequence 1, 0, 1, 0, 1, ... belongs to the fair coin on {-1, 1}, and 1, 0, 0, 0, ... to the point mass at 0; their weights are listed with the definition. No sequence that starts with 1, 0, 2 is a moment sequence on [-1, 1], since w_m(2, 1) = 1 - 2 = -1.

One level is not enough. A sequence that starts with 1, 0, -1 has the weights 0, 2, 0 for N = 2, the weights 1, 1 for N = 1 and the weight 1 for N = 0. For N = 3 the weights at s = 0 and s = 3 are m_3 - 2 and -2 - m_3. Their sum is -4, so one of them is negative whatever m_3 is, as it must be because the integral of q^2 is never negative. This example is also checked by hand.

**Theorem 1.21 (Moment sequences on [-1, 1] with the unique measure).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\exists! \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) < \infty \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}))\ \iff (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.existsUnique_measure_iff_momentWeight_nonneg` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

The same criterion with exactly one measure: existence is the preceding theorem, and two such measures have the same moments and are equal. So the finite measures carried by [-1, 1] correspond one to one to the real sequences with nonnegative weights.

**Theorem 1.22 (Probability measures have first term one).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}) \implies (\mu(\mathbb{R}) = 1 \iff m_{0} = 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.isProbabilityMeasure_iff_moment_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The moment of order zero is the total mass as a real number. An infinite mass has the real value 0, so m_0 = 1 also excludes infinite measures, and neither finiteness nor the support condition is needed.

**Theorem 1.23 (Moment sequences of probability measures on [-1, 1]).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ (\exists! \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) = 1 \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}))\ \iff m_{0} = 1 \land (\forall N, s \in \mathbb{N}, s \le N \implies 0 \le w_{m}(N,s))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HausdorffMomentInterval.existsUnique_probabilityMeasure_iff` (`✓ std3`). ∎

*Citation.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

The probability measures carried by [-1, 1] correspond one to one to the real sequences with m_0 = 1 and nonnegative weights. The condition m_0 = 1 is not implied by the weights: the zero sequence has zero weights and belongs to the zero measure.

## References

- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.ae_mem_Icc_approximant`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.approximant`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.approximant_real_univ`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.existsUnique_measure_iff_momentWeight_nonneg`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.existsUnique_probabilityMeasure_iff`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.exists_measure_iff_momentWeight_nonneg`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.exists_measure_of_momentWeight_nonneg`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.integral_pow_approximant`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.isFiniteMeasure_approximant`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.isProbabilityMeasure_iff_moment_zero`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.measure_eq_of_moments_eq`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_C_mul_X_pow`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_X_pow`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentFunctional_eq_integral`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_const_mul`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_eq_integral`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_eq_momentFunctional`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_nonneg`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.momentWeight_zero_zero`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.sum_choose_mul_momentWeight`
- Truth anchor: `D5/S3/Analysis/HausdorffMomentInterval.tendsto_integral_pow_approximant`
