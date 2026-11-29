# A Heat-Flow Obstruction to Omitting Jensen Shift Zero

## Abstract

Positive derivative shifts alone do not detect nonreal zeros, even along an exact backward heat flow.

**Definition 1.1 (The cosine heat family).**

$$\forall c\in \mathbb{R}, \forall t\in \mathbb{C}, \forall z\in \mathbb{C}, \operatorname{H}(c, t, z) = \operatorname{exp}(t) \operatorname{cos}(z) + c$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.cosineHeat` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The time variable is allowed to be complex as an analytic extension. On real time slices, this is a finite Fourier source with a constant mode and two opposite frequencies. It is a model family, not the theta source.

Newman and Wu discuss the case proportional to exp(t) cos(z)+2 in Constants of de Bruijn-Newman type in analytic number theory and statistical physics, section 3.2.1, Case 2 (https://arxiv.org/abs/1901.06596). The present statement links this model to the full Taylor Jensen rows; no mathematical priority is asserted.

**Definition 1.2 (Full Taylor derivatives).**

$$\forall c\in \mathbb{R}, \forall t\in \mathbb{R}, \forall k\in \mathbb{N}, \operatorname{gamma}(c, t, k) = \operatorname{iteratedDeriv}(k, x \mapsto \operatorname{exp}(t) \operatorname{cos}(x) + c, 0)$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.cosineHeatJet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient sequence consists of the actual real derivatives at zero. Every derivative order is retained. For a positive order k its value is exp(t) times the real part of i to the power k; the constant mode disappears. This convention differs from reindexing only the even derivatives.

**Theorem 1.3 (Positive derivatives remove the constant mode).**

$$\forall c\in \mathbb{R}, \forall t\in \mathbb{R}, \forall k\in \mathbb{N}, 0 < k \Rightarrow \operatorname{gamma}(c, t, k) = \operatorname{exp}(t) \operatorname{Re}((i)^{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.positive_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive derivative order, the jet equals exp(t) times the real part of i to that power. The constant c contributes only at order zero. This identity gives the coefficients of positive-shift rows.

**Theorem 1.4 (The complex binomial expansion).**

$$\forall w\in \mathbb{C}, \forall d\in \mathbb{N}, (1+w)^{d} = \operatorname{sum}(\operatorname{range}(d+1), k \mapsto \operatorname{choose}(d, k) (w)^{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.binomial_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum runs over k=0,...,d, with natural binomial coefficients viewed as complex numbers. It converts Jensen coefficient sums into powers of affine factors.

**Theorem 1.5 (Two affine powers evaluate each positive-shift row).**

$$\forall c\in \mathbb{R}, \forall t\in \mathbb{R}, \forall d\in \mathbb{N}, \forall n\in \mathbb{N}, 0 < n \Rightarrow \forall z\in \mathbb{C}, 2 \operatorname{eval}(\operatorname{J}(\operatorname{gamma}(c, t), d, n), z) = \operatorname{exp}(t) ((i)^{n} (1+i z)^{d} + (-i)^{n} (1-i z)^{d})$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.jensen_cosine_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here eval means evaluation after complexification of the real Jensen polynomial. The identity holds for every degree, including zero, and every positive shift. It supplies the two-frequency expression used both for positive-shift root location and for the shift-zero polar companion.

**Theorem 1.6 (Positive-degree rows at positive shifts coexist with a nonreal source zero).**

$$\forall t\in \mathbb{R}, \forall y\in \mathbb{R}, y \neq 0 \Rightarrow \operatorname{let} c = \operatorname{exp}(t) \operatorname{cosh}(y); (\forall u\in \mathbb{C}, \forall z\in \mathbb{C}, \operatorname{Ht}(c, u, z) = -\operatorname{Hzz}(c, u, z)) \land (\forall u\in \mathbb{R}, \forall d\in \mathbb{N}, \forall n\in \mathbb{N}, 0 < n \Rightarrow (\operatorname{Hyperbolic}(\operatorname{J}(\operatorname{gamma}(c, u), d, n)) \iff (0 < d \lor \operatorname{Even}(n)))) \land \operatorname{H}(c, t, \pi + i y) = 0 \land \operatorname{Im}(\pi + i y) \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.positive_shift_heat_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here Ht and Hzz denote the first time derivative and second spatial derivative of H. The first clause is the exact backward heat equation. The polynomial J is the repository's binomial Jensen transform of gamma. For a fixed nonzero y and chosen real time t, set c=exp(t) cosh(y). This single family has every positive-degree, positive-shift row hyperbolic at every real time, while pi+i*y is a nonreal zero at time t.

The complex evaluation of twice a positive-shift row is exp(u) times the sum i^n(1+i*z)^d+(-i)^n(1-i*z)^d. At a zero, the two summands have equal norm. Since d is positive, their affine factors also have equal norm. Their squared norms differ by minus four times Im(z), so every polynomial root is real. The source zero follows instead from cos(pi+i*y)=-cosh(y).

The exact row classification includes degree zero: even positive shifts give nonzero constants, whereas odd shifts give the zero polynomial, which fails the stated root-location predicate. The conclusion identifies information lost by omitting shift zero when hyperbolicity alone is used. The full Taylor sequence has alternating even derivatives, so the model does not satisfy a separate nonnegative-coefficient premise. It does not establish a criterion or collision threshold for the actual theta heat flow, nor does it prove the sharp finite-degree secant thresholds for shift zero.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.binomial_power`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.cosineHeat`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.cosineHeatJet`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.jensen_cosine_eval`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.positive_jet`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction.positive_shift_heat_counterexample`
- Dependency: [D5/S3/Zeros/Jensen/JensenPolynomialObstruction](../../Zeros/Jensen/JensenPolynomialObstruction.md)
