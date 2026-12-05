# Complete monotonicity of the exponential digamma defect

## Abstract

The exponential digamma defect violates the signed derivative inequalities on the positive half-line.

**Definition 1.1 (The exponential digamma defect).**

$$\forall x: Real, Q\left(x\right) = \operatorname{Real}.\operatorname{exp}\left(logDeriv\left(\operatorname{Real}.\operatorname{Gamma}, x + 1\right)\right) - x$$

*Formalization.* `D5/S3/Analytic/QiGuoExpDigamma/Refutation.Q` (`✓ std3`).

*Citation.* Feng Qi and Bai-Ni Guo (2009). *Sharp inequalities for the psi function and harmonic numbers*. DOI: [10.48550/arXiv.0902.2524](https://doi.org/10.48550/arXiv.0902.2524). URL: <https://arxiv.org/abs/0902.2524v1>.

*Commentary.*

Equation (6) defines Q(x) = exp(ψ(x + 1)) − x for x > −1. The real logarithmic derivative logDeriv Real.Gamma is ψ on positive arguments.

**Definition 1.2 (Complete monotonicity on the positive half-line).**

$$claim = \operatorname{D5}.\operatorname{S3}.\operatorname{Analytic}.\operatorname{ExpRatioCM}.\operatorname{Defs}.\operatorname{CompletelyMonotoneOn}\left(Q\right)$$

*Formalization.* `D5/S3/Analytic/QiGuoExpDigamma/Refutation.claim` (`✓ std3`).

*Citation.* Feng Qi and Cristinel Mortici (2015). *Some inequalities for the trigamma function in terms of the digamma function*. DOI: [10.48550/arXiv.1503.03020](https://doi.org/10.48550/arXiv.1503.03020). URL: <https://arxiv.org/abs/1503.03020v1>.

*Commentary.*

Qi–Mortici §1.1, p. 2: “By the way, as a conjecture posed in [15, Remark 3.6], the complete monotonicity of the function Q(x) on (0, ∞) still keeps open.” For this analytic Q, ContDiffOn at rank ω in the reused predicate is equivalent to the published smoothness condition at rank ∞ with the same sign inequalities. The predicate requires the inequality (−1)ᵏQ⁽ᵏ⁾(x) ≥ 0 for all positive real x and all natural k, including zero.

**Theorem 1.3 (A negative signed derivative at a positive point).**

$$\neg (\operatorname{D5}.\operatorname{S3}.\operatorname{Analytic}.\operatorname{ExpRatioCM}.\operatorname{Defs}.\operatorname{CompletelyMonotoneOn}\left(Q\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/QiGuoExpDigamma/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/qi-mortici-exp-digamma` (refuted) by `D5/S3/Analytic/QiGuoExpDigamma/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"qi-mortici-exp-digamma","declaration_gid":"D5/S3/Analytic/QiGuoExpDigamma/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Feng Qi and Cristinel Mortici (2015). *Some inequalities for the trigamma function in terms of the digamma function*. DOI: [10.48550/arXiv.1503.03020](https://doi.org/10.48550/arXiv.1503.03020). URL: <https://arxiv.org/abs/1503.03020v1>.

*Acknowledgement.* Feng Qi and Bai-Ni Guo (2009). *Sharp inequalities for the psi function and harmonic numbers*. DOI: [10.48550/arXiv.0902.2524](https://doi.org/10.48550/arXiv.0902.2524). URL: <https://arxiv.org/abs/0902.2524v1>.

*Acknowledgement.* Google LLC (Google DeepMind) (2026). *Cryptids — formal RH Chebyshev psi estimate and analytic source closure*. URL: <https://github.com/google-deepmind/cryptids/blob/e5f59ed70d1549a61ef8873a6fbae9268fdbd557/Cryptids/Semantics/Riemann/Analytic.lean>.

*Commentary.*

The frozen DigammaBinet Foundation supplies differentiableOn_digamma_rightHalfPlane, digamma_ofReal_eq_deriv_log_Gamma and ofReal_ne_neg_natCast_of_pos. On the open right half-plane the first gives analyticity by Mathlib's analyticOnNhd. For positive real s the second, with Mathlib's real logarithmic derivative identity, identifies the real digamma, and the third excludes all poles in the recurrence. These inputs reuse the Cryptids proof by Google LLC (Apache-2.0).

For every x > −1 and every natural N, some natural k ≥ N has (−1)ᵏQ⁽ᵏ⁾(x) < 0. This order may depend on x and N. In particular the proof applies this fact at x = 1. For s = x + 1 > 0 the recurrence gives exp(ψ(s)) = exp(−1/s) exp(ψ(s + 1)). Its smooth extension through zero has all derivatives zero there and is positive for positive s. No derivative can be nonpositive throughout an interval (0, b), by repeated application of the mean value theorem from zero.

For k ≥ 2 the affine correction has zero kth derivative. If all signed derivatives from a given order onward had nonnegative signs at x, Taylor expansion of a sufficiently high odd derivative on the complex disk centered at s = x + 1 of radius s would propagate those signs left to 0 < s′ < s. The odd derivative would then be nonpositive throughout that interval, contradicting the endpoint argument. The endpoint argument at order three also gives Q'''(x) > 0 at some point in every interval (−1, −1 + ε) with ε > 0.

Qi–Guo Remark 5 asks for complete monotonicity on (−1, ∞): “It is conjectured that the function Q(x) defined in (6) is completely monotonic on (−1, ∞), that is, (−1)ᵏ[Q(x)]⁽ᵏ⁾ ≥ 0 on (−1, ∞) for k ≥ 0.” Restricting its sign inequalities to x > 0 includes the witness at x = 1.

## References

- Truth anchor: `D5/S3/Analytic/QiGuoExpDigamma/Refutation.Q`
- Truth anchor: `D5/S3/Analytic/QiGuoExpDigamma/Refutation.claim`
- Truth anchor: `D5/S3/Analytic/QiGuoExpDigamma/Refutation.result`
- Dependency: [D5/S3/Analytic/ExpRatioCM/Defs](../ExpRatioCM/Defs.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/DigammaBinet/Foundation](../../Weil/Mertens/Cryptids/DigammaBinet/Foundation.md)
