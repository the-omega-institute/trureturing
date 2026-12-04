# Explicit prime counting

## Abstract

PrimesBelow(x) counts primes strictly less than the real number x. I(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.

**Theorem 1.1 (Explicit prime counting).**

$$\forall x \in \mathbb{R}, \operatorname{PsiEstimate} \land 1 \leq x \longrightarrow \left|\operatorname{PrimesBelow}\left(x\right) - \operatorname{I}\left(x\right)\right| \leq 12001 + 4 \cdot \sqrt{x} \cdot \log(x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PrimesBelow(x) counts primes strictly less than the real number x. I(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.

PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000. The Chebyshev prime-power comparison transfers it to theta. Abel summation gives the inclusive estimate with constant 12000, and changing to the strict count costs at most one.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox.primeApprox`
