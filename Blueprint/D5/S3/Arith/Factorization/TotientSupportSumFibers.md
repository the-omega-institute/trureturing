# Totient and prime-support sum fibers

## Abstract

An injective subset construction gives common totients and large support-sum fibers.

**Definition 1.1 (Upper half interval primes).**

$$\forall m \in \mathbb{N},\; \operatorname{upperPrimes}\left(m\right) = \operatorname{primesLE}\left(2 \cdot m\right) \setminus \operatorname{primesLE}\left(m\right)$$

*Formalization.* `D5/S3/Arith/Factorization/TotientSupportSumFibers.upperPrimes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These primes lie strictly above m and at most 2m.

**Definition 1.2 (The common Euler totient).**

$$\forall B \in \mathbb{N},\; \forall m \in \mathbb{N},\; \operatorname{commonTotient}\left(B, m\right) = B \cdot \operatorname{phi}\left(\operatorname{primorial}\left(m\right)\right) \cdot \prod_{p \in \operatorname{upperPrimes}\left(m\right)} (p - 1)$$

*Formalization.* `D5/S3/Arith/Factorization/TotientSupportSumFibers.commonTotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a positive base B supported on primes at most m, every member of the family has this totient.

**Definition 1.3 (Distinct prime support sum).**

$$\forall n \in \mathbb{N},\; \operatorname{supportSum}\left(n\right) = \sum_{p \in \operatorname{primeFactors}\left(n\right)} (p - 1)$$

*Formalization.* `D5/S3/Arith/Factorization/TotientSupportSumFibers.supportSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum ranges once over each prime divisor. Subtraction is natural.

**Theorem 1.4 (A large simultaneous fiber).**

$$\forall B \in \mathbb{N},\; \forall m \in \mathbb{N},\; \forall K \in \mathbb{N},\; ((3 \le m) \land ((0 < B) \land ((\operatorname{primeFactors}\left(B\right) \subseteq \operatorname{primesLE}\left(m\right)) \land ((2 \cdot m)^{2} \cdot K \le 2^{\operatorname{card}\left(\operatorname{upperPrimes}\left(m\right)\right)})))) \Rightarrow (\exists s \in \mathbb{N},\; (s < (2 \cdot m)^{2}) \land (\exists W \in \operatorname{Finset}\left(\mathbb{N}\right),\; (K \le \operatorname{card}\left(W\right)) \land (\forall n \in \mathbb{N},\; (n \in W) \Rightarrow ((4 \le n) \land ((\neg (\operatorname{Prime}\left(n\right))) \land ((\operatorname{phi}\left(n\right) = \operatorname{commonTotient}\left(B, m\right)) \land (\operatorname{supportSum}\left(n\right) = s)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Factorization/TotientSupportSumFibers.exists_large_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be the primes at most m, R the upper-half primes, and P the primorial of m. For each subset A of R form n=(P times the product of p in A) times (B times the product of p-1 in R outside A). Each prime dividing p-1 belongs to Q, so the exact prime support is Q union A. Intersecting it with R recovers A. Euler's totient product gives the same commonTotient for every A. The primes 2 and 3 both divide n, and the support sum is below (2m)^2. The finite pigeonhole principle applied to the powerset then yields the stated cardinality and common sum.

**Theorem 1.5 (The base lower bound).**

$$\forall B \in \mathbb{N},\; \forall m \in \mathbb{N},\; B \le \operatorname{commonTotient}\left(B, m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Factorization/TotientSupportSumFibers.le_commonTotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The totient of the primorial and each predecessor factor are positive. The lower bound holds for all natural B and m.

## References

- Truth anchor: `D5/S3/Arith/Factorization/TotientSupportSumFibers.commonTotient`
- Truth anchor: `D5/S3/Arith/Factorization/TotientSupportSumFibers.exists_large_fiber`
- Truth anchor: `D5/S3/Arith/Factorization/TotientSupportSumFibers.le_commonTotient`
- Truth anchor: `D5/S3/Arith/Factorization/TotientSupportSumFibers.supportSum`
- Truth anchor: `D5/S3/Arith/Factorization/TotientSupportSumFibers.upperPrimes`
