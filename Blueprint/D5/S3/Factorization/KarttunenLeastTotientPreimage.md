# Karttunen's Least GCD–Totient Preimage Divisibility

## Abstract

For every natural n greater than one, the least positive gcd-totient preimage exists and is divisible by n times its greatest prime factor.

**Theorem 1.1 (The greatest prime factor supplies an extra divisor).**

$$\forall n \in \mathbb{N},\; 1 < n \Rightarrow \left(\exists m \in \mathbb{N},\; IsLeast\left(\{k \in \mathbb{N} \mid 0 < k \land gcd\left(k, phi\left(k\right)\right) = n\}, m\right) \land n \times maxPrimeFac\left(n\right) \mid m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/KarttunenLeastTotientPreimage.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a129598-karttunen-least-totient-preimage` (proved) by `D5/S3/Factorization/KarttunenLeastTotientPreimage.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a129598-karttunen-least-totient-preimage","declaration_gid":"D5/S3/Factorization/KarttunenLeastTotientPreimage.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Antti Karttunen (2007). *OEIS A129598, a(n) = n * A111089(n)*. URL: <https://oeis.org/A129598>.

*Commentary.*

OEIS A129598 Conjecture 2 asks whether A129598(n) divides A050399(n) for every n greater than one. On this domain A129598(n) equals n times maxPrimeFac(n), the greatest prime factor of n. A050399(n) is the least positive k with gcd(k, phi(k)) = n, where phi is Euler's totient. IsLeast gives both membership in that positive preimage set and a lower bound on all its elements. The same witness m satisfies the divisibility.

For existence, take the squarefree radical r of n, write d = gcd(r, phi(r)), and use (n/d)r. Here d divides n and every prime of n/d is already in r. The totient product formula therefore scales the gcd by n/d.

If a prime q divides the least preimage m but does not divide n, then q cannot divide phi(m). The prime-square totient lemma forces q to occur only once. Write m = qu and d = gcd(u, phi(u)). Removing q from the first gcd argument leaves n = gcd(u, (q - 1)phi(u)). Cancelling d gives n = dt with t = gcd(u/d, q - 1). Since t divides u and 0 < t < q, the positive number tu has gcd-totient value n and is smaller than m. Thus every prime of m divides n.

Now take r to be the radical of m and p to be the greatest prime factor of n. Since n divides m, p divides r. Every prime q of r is at most p, so p divides none of the factors q - 1 of phi(r). Hence gcd(r, phi(r)) and p are coprime divisors of r. The scaling identity gives n = (m/r) gcd(r, phi(r)), so multiplying their product by m/r proves that n times p divides m.

## References

- Truth anchor: `D5/S3/Factorization/KarttunenLeastTotientPreimage.result`
- Dependency: [D5/S3/Factorization/LehmerTotientDichotomy](LehmerTotientDichotomy.md)
