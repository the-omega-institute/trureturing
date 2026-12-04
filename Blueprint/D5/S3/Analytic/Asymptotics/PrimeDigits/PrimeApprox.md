# Explicit prime counting

## Abstract

primesLT(x) counts primes strictly less than the real number x. li(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.

**Definition 1.1 (Pointwise Chebyshev psi estimate).**

$$\operatorname{PsiEstimate} = \forall x \in \mathbb{R}, 5000 \leq x \longrightarrow \left|\operatorname{Chebyshev.psi}\left(x\right) - x\right| \leq \frac{7}{8} \cdot \sqrt{x} \cdot \log\left(x\right)^{2}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.PsiEstimate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The predicate is a bound on Chebyshev.psi at every real x at least 5000.

**Definition 1.2 (Logarithmic integral starting at two).**

$$\forall x \in \mathbb{R}, \operatorname{li}\left(x\right) = \operatorname{ite}\left(2 \leq x, \int_{2}^{x} \frac{1}{\log\left(t\right)} dt, 0\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.li` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is zero below two.

**Definition 1.3 (Prime count with strict real cutoff).**

$$\forall x \in \mathbb{R}, \operatorname{primesLT}\left(x\right) = \operatorname{Nat.primeCounting}'\left(\operatorname{Nat.ceil}\left(x\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primesLT` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Lean the expression is Nat.primeCounting' of the natural ceiling of x, cast to the reals.

**Theorem 1.4 (Lower bound on the logarithm of two).**

$$\frac{1}{2} < \log\left(2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.log_two_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This gives strict positivity of the logarithm by a quantitative margin.

**Theorem 1.5 (Two bounds on the logarithm of ten).**

$$2 < \log\left(10\right) \land \log\left(10\right) < 3$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.log_ten_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both bounds are strict.

**Theorem 1.6 (Inclusive prime-count approximation).**

$$\forall x \in \mathbb{R}, \operatorname{PsiEstimate} \land 1 \leq x \longrightarrow \left|\operatorname{Nat.primeCounting}\left(\lfloor x\rfloor_{\mathbb{N}}\right) - \operatorname{li}\left(x\right)\right| \leq 12000 + 4 \cdot \sqrt{x} \cdot \log\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inclusive count is the real cast of Nat.primeCounting applied to the natural floor of x. It supplies the denominator estimate for the two-scale band.

**Theorem 1.7 (Explicit prime counting).**

$$\forall x \in \mathbb{R}, \operatorname{PsiEstimate} \land 1 \leq x \longrightarrow \left|\operatorname{primesLT}\left(x\right) - \operatorname{li}\left(x\right)\right| \leq 12001 + 4 \cdot \sqrt{x} \cdot \log(x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

primesLT(x) counts primes strictly less than the real number x. li(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.

PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000. The Chebyshev prime-power comparison transfers it to theta. Abel summation gives the inclusive estimate with constant 12000, and changing to the strict count costs at most one.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.PsiEstimate`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.li`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.log_ten_bounds`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.log_two_half`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox_le`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primesLT`
