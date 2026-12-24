# Square Differences of Powers of a Power of Two and Its Predecessor

## Abstract

Like powers of a power of two and its predecessor differ by a square only for exponents at most one and for eight cubed minus seven cubed.

**Theorem 1.1 (Classification of the square values).**

$$\begin{aligned}\forall d,L\in \mathbb{N}, 1 \le d \Rightarrow\\(\exists m\in \mathbb{Z}, (2^{d})^{L}-(2^{d}-1)^{L}=m^{2}) \Leftrightarrow (L \le 1 \lor (d=3 \land L=3))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PowerTwoDifferenceSquare.isSquare_two_pow_pow_sub_iff` (`✓ std3`). ∎

*Citation.* Maohua Le and Gökhan Soydan (2020). *A brief survey on the generalized Lebesgue-Ramanujan-Nagell equation*. DOI: [10.48550/arXiv.2001.09617](https://doi.org/10.48550/arXiv.2001.09617). URL: <https://arxiv.org/abs/2001.09617>.

*Commentary.*

The exponents d and L are natural numbers and the difference is taken in the integers. Put D = 2^d - 1. For L at most one the values are 0 and 1, and for d = L = 3 the value is 512 - 343 = 13^2. The condition d at least 1 is needed, since for d = 0 the value is 0 or 1 for every L.

Let L be at least two. If d = 1 then D = 1, and if L is even then D^L is an odd square. In both cases the value is 3 modulo 4 and is not a square. If d is even and L is odd, let m be the square root and h = dL/2. The factors 2^h - m and 2^h + m of D^L are coprime, so they are L-th powers a^L and b^L, and a^L + b^L = 2^(h+1). Since L is odd, a + b carries the same power of two as a^L + b^L. Hence 2^(h+1) divides a + b, which is smaller than a^L + b^L because ab = D is at least 3.

Let d be odd and at least three, and let L = 2k + 1. A square value gives odd integers x and y = D^k with x^2 + D y^2 = 2^(dL), and the sign of x can be chosen with x congruent to y modulo 4. Then 2^(d-1) divides x - y with odd quotient. Multiplying x + y sqrt(-D) by 1 - sqrt(-D) and dividing by 2^(d-1) gives another odd solution, normalized in the same way, with the exponent of two lowered by d - 2. The descent ends at the solutions 1 + sqrt(-D) and its negative. Hence there is t at least 1 with dL = (d-2)t + 2 and 2^(t-1)(x + y sqrt(-D)) equal to (1 + sqrt(-D))^t up to sign.

For odd d neither 2 nor 3 divides D. Let p be a prime factor of D. In the binomial expansion of the imaginary part of (1 + sqrt(-D))^t the first term is t. If p^a divides t, every later term is divisible by p^(a+1), because 2i + 1 is less than 5^i for i at least 1. It follows that a power of D dividing the imaginary part divides t. So D^k is at most t. For d = 3 this reads 7^k at most 6k + 1 and leaves only k = 1. For d at least 5 it contradicts Bernoulli's inequality.

The classification is not new in substance. Theorem 2.7 of the cited survey of Le and Soydan, which combines results of Bugeaud (2001), Bugeaud and Shorey (2001) and Le, lists all D for which x^2 + D^m = 2^(n+2) has more than one solution in positive integers x, m, n. For D = 2^d - 1 with d at least 4 the only two solutions have m = 1, and for D = 7 the only solution with m greater than 1 is 13^2 + 7^3 = 2^9. This gives the statement for d at least 3; the cases d = 1 and d = 2 follow from residues modulo 4 and 8. For odd L at least 5 the statement also follows from the theorem of Darmon and Merel that x^n + y^n = z^2 has no nontrivial primitive solution for n at least 4. The proof given here is an independent elementary one and uses neither result.

## References

- Truth anchor: `D5/S3/Factorization/PowerTwoDifferenceSquare.isSquare_two_pow_pow_sub_iff`
