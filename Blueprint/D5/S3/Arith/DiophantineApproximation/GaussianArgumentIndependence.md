# Arguments of Gaussian Integers

## Abstract

The arguments of Gaussian integers, divided by π and taken together with 1, are linearly independent over the rational numbers exactly when no product of powers of the integers and their conjugates has an integral fourth power. For Gaussian primes only the norms matter.

**Theorem 1.1 (Independence and fourth powers).**

$$\begin{aligned}\forall z:I\to \mathbb{Z}[i]:\\(1, (\operatorname{arg}(z_{j})/\pi)_{j\in I})\text{ linearly independent over }\mathbb{Q} \iff\\\neg \exists e:I\to \mathbb{Z}\text{ of finite support }, e \neq 0 \land \exists n\in \mathbb{Z}, (\prod_{j\in I} z_{j}^{\operatorname{max}(e_{j},0)}\cdot \overline{z_{j}}^{\operatorname{max}(-e_{j},0)})^{4}=n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence.linearIndependent_arg_div_pi_iff` (`✓ std3`). ∎

*Citation.* John H. Conway, Charles Radin, Lorenzo Sadun (1998). *On Angles Whose Squared Trigonometric Functions are Rational*. DOI: [10.48550/arXiv.math-ph/9812019](https://doi.org/10.48550/arXiv.math-ph/9812019). URL: <https://arxiv.org/abs/math-ph/9812019>.

*Commentary.*

Here arg is the argument in the interval (-π, π], and another choice of the argument changes nothing, because it adds an even integer to arg(z)/π. The index set I is arbitrary. The exponent vector e has finite support, so the product is finite; for finite I this is no restriction. Linear independence refers to the family formed by the number 1 and the numbers arg(z_j)/π, so a repeated value makes it dependent. With the convention arg 0 = 0 no z_j has to be nonzero: if some z_j is zero, both sides are false.

The main step concerns one nonzero Gaussian integer w = a + bi: its argument is a rational multiple of π if and only if w⁴ is a rational integer. The number cos(2 arg w) = (a² - b²)/(a² + b²) is rational. If arg w is a rational multiple of π, Niven's theorem leaves only the values 0, ±1/2 and ±1. The values ±1/2 would give a² = 3b² or b² = 3a², which is impossible for integers that are not both zero. In the other cases ab(a² - b²) = 0, and the imaginary part of w⁴ is 4ab(a² - b²). Conversely, if w⁴ is real, then sin(4 arg w) = 0.

Arguments add modulo 2π, so the argument of the product W attached to e differs from the sum of the numbers e_j arg(z_j) by an integral multiple of 2π. A linear relation over the rational numbers, after multiplication by a common denominator, says that such a sum is a rational multiple of π for some e ≠ 0. By the main step this means that W⁴ is a rational integer.

Conway, Radin and Sadun (arXiv:math-ph/9812019, section 2) use the additivity of arguments and the fact that a product with argument in πZ is real; they do not state this criterion for arbitrary Gaussian integers.

**Theorem 1.2 (Gaussian primes).**

$$\begin{aligned}\forall q:I\to \mathbb{Z}[i], (\forall j\in I, q_{j}\text{ prime }) \implies\\((1, (\operatorname{arg}(q_{j})/\pi)_{j\in I})\text{ linearly independent over }\mathbb{Q} \iff\\(\forall j\in I, \exists p\text{ prime }, p\equiv 1\pmod{4} \land N(q_{j})=p)\\\land (\forall i,j\in I, i \neq j \implies N(q_{i}) \neq N(q_{j})))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence.linearIndependent_arg_prime_div_pi_iff` (`✓ std3`). ∎

*Citation.* John H. Conway, Charles Radin, Lorenzo Sadun (1998). *On Angles Whose Squared Trigonometric Functions are Rational*. DOI: [10.48550/arXiv.math-ph/9812019](https://doi.org/10.48550/arXiv.math-ph/9812019). URL: <https://arxiv.org/abs/math-ph/9812019>.

*Commentary.*

N(a + bi) = a² + b² is the norm. The index set I is again arbitrary. In particular, one Gaussian prime over each rational prime p ≡ 1 (mod 4) gives an infinite independent family.

Suppose that the norms are distinct primes congruent to 1 modulo 4 and that W⁴ is a rational integer for some e ≠ 0. Replacing e by -e replaces W by its conjugate, so some e_j may be taken positive. Then q_j divides W, hence W⁴, which equals the fourth power of the conjugate of W. So q_j divides one of the factors of that conjugate. Comparison of norms shows that this factor is the conjugate of q_j. A Gaussian integer a + bi that divides its conjugate has the same fourth power as its conjugate, so ab(a² - b²) = 0, and its norm is a square or even. This contradicts the choice of the norm. A Gaussian integer of prime norm is prime, so primality need not be checked for this direction.

Conversely, each excluded case gives a relation. The norm of a Gaussian prime is a prime p or the square p². If it is p², then q⁴ = p⁴. If it is 2, then q⁴ = -4. An odd prime norm is a sum of two squares and hence congruent to 1 modulo 4. If two members q and r of the family have the same norm, then q divides r or the conjugate of r, and accordingly the fourth power of q times the conjugate of r, or of qr, is the fourth power of the norm.

The argument from unique factorization is in section 2 of Conway, Radin and Sadun (arXiv:math-ph/9812019), who attribute the method to Størmer; they state the independence for one chosen Gaussian prime over each p ≡ 1 (mod 4) and do not state the converse for an arbitrary family of Gaussian primes.

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence.linearIndependent_arg_div_pi_iff`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence.linearIndependent_arg_prime_div_pi_iff`
