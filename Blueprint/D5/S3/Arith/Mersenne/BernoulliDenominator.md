# Bernoulli Denominators and Mersenne Numbers

## Abstract

The denominator of the Bernoulli number with index n always divides 2(2^n - 1). Three times the denominator divides it exactly when six divides n, equals it exactly for n = 6 and n = 12, and exceeds it exactly for n = 0, 1, 2 and 4.

**Theorem 1.1 (Divisibility, equality and order against twice a Mersenne number).**

$$\forall n \in \mathbb{N},\; (\operatorname{den}(B_{n}) \mid 2(2^{n} - 1)) \land \left(((3\operatorname{den}(B_{n}) \mid 2(2^{n} - 1)) \Leftrightarrow (6 \mid n)) \land \left(((3\operatorname{den}(B_{n}) = 2(2^{n} - 1)) \Leftrightarrow (n = 6 \lor n = 12)) \land ((2(2^{n} - 1) < 3\operatorname{den}(B_{n})) \Leftrightarrow (n = 0 \lor \left(n = 1 \lor \left(n = 2 \lor n = 4\right)\right)))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Mersenne/BernoulliDenominator.bernoulli_den_dvd_twice_mersenne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here den is the reduced positive denominator of the rational Bernoulli number, with B_1 = -1/2. For even n the number 2(2^n - 1) is divisible by three, and with A = 2(2^n - 1)/3 the last three clauses compare den with the integer A: den divides A exactly when six divides n, equals A exactly for n = 6 and n = 12, and exceeds A exactly for n = 0, 2 and 4. For odd n the number 2(2^n - 1) leaves remainder two on division by three, so there is no such integer; the denominator is two for n = 1 and one for odd n at least three, and the clauses hold directly.

Let n be even and positive. By the frozen denominator formula, which is the von Staudt-Clausen theorem, the denominator is the product of the primes p for which p - 1 divides n. Two divides 2(2^n - 1), and by Fermat every odd prime of the product divides 2^n - 1. The primes are distinct, so the denominator divides 2(2^n - 1) = 3A. Every prime of the product other than three therefore divides A. The prime three always belongs to the product, and it divides A exactly when nine divides 2^n - 1, which holds exactly when six divides n.

For equality and order put n = 2m. The odd primes of the product have the form 2e + 1 with e a divisor of m. Pairing e with m/e gives (2e + 1)(2m/e + 1) at most 6m + 3, so the denominator is at most 2(6m + 3)^s, where s counts the divisors e of m with e^2 at most m. For every m at least seven this is less than A: the inequality s at most the square root of m suffices except at m = 9, where s = 2 gives it directly. For n = 2, 4, 6, 8, 10, 12 the denominators are 6, 30, 42, 30, 66, 2730 and the values of A are 2, 10, 42, 170, 682, 2730, which settles the remaining cases.

## References

- Truth anchor: `D5/S3/Arith/Mersenne/BernoulliDenominator.bernoulli_den_dvd_twice_mersenne`
- Dependency: [D5/S3/Arith/McKeanTodaPrimes/Result](../McKeanTodaPrimes/Result.md)
