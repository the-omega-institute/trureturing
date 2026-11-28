# A deterministic arm at equality in the winner’s bias bound

## Abstract

Equality in the sharp winner’s bias bound for independent arms forces a deterministic zero arm.

**Theorem 1.1 (Strict inequality on the product space).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let M ≥ 2. Arm i takes the value uᵢ > 0 with probability pᵢ ∈ (0,1) and −pᵢuᵢ/(1−pᵢ) otherwise. Under the independent product law, the expected maximum is strictly smaller than √((M−1)/(2M)) times the square root of the sum of the arm variances.

Order the arms by decreasing up value and choose an arm with maximal down value. The first up arm gives the positive contribution, and the chosen arm gives the maximum when every arm is down. If there are arms after the chosen arm, the mixed term in the sum-of-squares identity makes the bound for its coefficient strict. If the chosen arm is last, its variance is positive and its coefficient is zero. This makes the bound using the total variance strict. The sum-of-squares identity is from Appendix E of Viakhirev, Borodin and Mkrtchian, arXiv:2610.31948v1.

**Theorem 1.2 (Applying the mixture bound to a finite product law).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite index set, give each arm a finite outcome set and a finite component set. Its marginal mᵢ(x) equals the sum of wᵢ(a)Kᵢ(a,x) over components a, pointwise in x. Each weight wᵢ(a) and kernel value Kᵢ(a,x) is nonnegative. The weights sum to one for each arm, and each arm's designated subset of components has positive total weight.

Let f be a real objective and v a nonnegative real statistic on outcome tuples, and let c ≥ 0. On each branch, sum f and v against the product of the selected kernels. Assume the branch sum of f is at most c times the square root of the branch sum of v, with strict inequality whenever every selected component is designated. Choosing one positive-weight designated component per arm gives a strict branch of positive product weight. Then the sum of f against the product of the original marginals is strictly below c times the square root of the corresponding sum of v. The proof expands both sums into branch sums and applies the strictness transfer for product mixtures.

**Definition 1.3 (Total variance).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.totalVariance`

*Formalization.* `D5/S3/Estimation/WinnersBiasDeterministicArm.totalVariance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

For a measure P on a measurable space and M real arms Z indexed by Fin M, totalVariance P Z is the sum over the arms of their Mathlib variances with respect to P.

**Definition 1.4 (Expected pointwise maximum).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.winnerBias`

*Formalization.* `D5/S3/Estimation/WinnersBiasDeterministicArm.winnerBias` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

For a measure P on a measurable space and M real arms Z indexed by Fin M, winnerBias P Z is the real integral with respect to P of the pointwise real supremum of the range of the arms. This supremum is their maximum when the family is nonempty.

**Definition 1.5 (Sharp independent-arm constant).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.sharpConstant`

*Formalization.* `D5/S3/Estimation/WinnersBiasDeterministicArm.sharpConstant` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

For a natural arm count M, sharpConstant M is √((M−1)/(2M)), with M cast to the reals before subtraction and division.

**Definition 1.6 (The deterministic-arm conjecture).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.claim`

*Formalization.* `D5/S3/Estimation/WinnersBiasDeterministicArm.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

On an arbitrary probability space, let M ≥ 2 and let the M real, square-integrable, mean-zero arms be mutually independent. If the total variance V is positive and the expected maximum equals √((M−1)/(2M))√V, there exists a fixed arm index whose arm is zero almost surely under the original probability measure.

**Theorem 1.7 (Equality forces an almost surely zero arm).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.result`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasDeterministicArm.result` (`✓ std3`). ∎

*Resolves.* `Problems/viakhirev-borodin-mkrtchian-deterministic-arm` (proved) by `D5/S3/Estimation/WinnersBiasDeterministicArm.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"viakhirev-borodin-mkrtchian-deterministic-arm","declaration_gid":"D5/S3/Estimation/WinnersBiasDeterministicArm.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

Exact finite replacement preserves the expected maximum, each mean and each variance. Place all replacement values and zero on one finite support, summing the masses of repeated labels. The centered two-point mixtures reconstruct the masses there pointwise. Their product branches evaluate the maximum and the sum of squared coordinates as Bernoulli expectations.

A zero component sends both Bernoulli outcomes to zero. Use one such component as the floor and retain any further zero components as zero-valued arms in the remaining M−1 slots. The zero-floor bound then has the sharp constant for M arms. Every all-nondegenerate branch has a strict deficit. If every original variance is positive, such a branch has positive mixture weight, so the expected maximum is strictly below the bound. Equality thus forces a zero variance, which gives an almost surely zero arm.

## References

- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.claim`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.result`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.sharpConstant`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.totalVariance`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_lt`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.winnerBias`
- Dependency: [D5/S3/Estimation/WinnersBiasFiniteMarginals](WinnersBiasFiniteMarginals.md)
