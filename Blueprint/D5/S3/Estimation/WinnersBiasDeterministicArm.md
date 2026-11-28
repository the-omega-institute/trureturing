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

If each finite marginal equals its mixture pointwise, the product of those marginals evaluates each test function as a weighted sum of branch expectations. Apply this identity to the objective and to the nonnegative variance statistic to transfer the strict inequality to the product law.

**Definition 1.3 (The deterministic-arm conjecture).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.claim`

*Formalization.* `D5/S3/Estimation/WinnersBiasDeterministicArm.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

On an arbitrary probability space, let M ≥ 2 and let the M real, square-integrable, mean-zero arms be mutually independent. If the total variance V is positive and the expected maximum equals √((M−1)/(2M))√V, one arm is zero almost surely.

**Theorem 1.4 (Equality forces an almost surely zero arm).**

Lean statement: `D5/S3/Estimation/WinnersBiasDeterministicArm.result`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasDeterministicArm.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Viakhirev, Kirill Borodin, Grach Mkrtchian (2026). *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*. DOI: [10.48550/arXiv.2610.31948](https://doi.org/10.48550/arXiv.2610.31948). URL: <https://arxiv.org/abs/2610.31948v1>.

*Commentary.*

Exact finite replacement preserves the expected maximum, each mean and each variance. Place all replacement values and zero on one finite support, summing the masses of repeated labels. The centered two-point mixtures reconstruct the masses there pointwise. Their product branches evaluate the maximum and the sum of squared coordinates as Bernoulli expectations.

A zero component sends both Bernoulli outcomes to zero. Use one such component as the floor and retain any further zero components as zero-valued arms in the remaining M−1 slots. The zero-floor bound then has the sharp constant for M arms. Every all-nondegenerate branch has a strict deficit. If every original variance is positive, such a branch has positive mixture weight, so the expected maximum is strictly below the bound. Equality thus forces a zero variance, which gives an almost surely zero arm.

## References

- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.claim`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.result`
- Truth anchor: `D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_lt`
- Dependency: [D5/S3/Estimation/WinnersBiasFiniteMarginals](WinnersBiasFiniteMarginals.md)
