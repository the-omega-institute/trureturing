---
bibkey: murrusanna2018kregularity
authors: Nadir Murru and Carlo Sanna
year: 2018
title: "On the k-regularity of the k-adic valuation of Lucas sequences"
doi: 10.5802/jtnb.1025
url: https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1025/
claim: "For a nondegenerate Lucas sequence and a prime p at least five that divides the discriminant and is coprime to the constant coefficient, the first p-divisible term is at index p and has valuation one."
strata_touched:
  - D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum
  - D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation
license: citation-only
triage: anchor
---

# The rank exponent at a prime dividing the discriminant

## Verified locator

- DOI https://doi.org/10.5802/jtnb.1025
- Publisher https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1025/

## Mathematical scope

Murru and Sanna use $u_{n+2}=a u_{n+1}+b u_n$ with $u_0=0$, $u_1=1$, $b\ne0$, and characteristic-root ratio not a root of unity. Set $a=P$ and $b=-Q$ to get $u_n=U_n(P,Q)$ and discriminant $P^2-4Q$. Their valuation formula assumes $p\nmid Q$. Lemma 2.7 gives rank $p$ when $p$ divides the discriminant. In that case at $p\ge5$, Theorem 1.5 gives $\nu_p(U_p)=\nu_p(p)=1$. The authors cite Sanna's 2016 Theorem 1.5 and explain why its proof works without coprime integer coefficients. [Theorem 1.5, pp. 229–230, and Lemma 2.7, p. 232](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1025.pdf)

For coprime $a,b$ and a nondegenerate sequence, Sanna’s Lemma 3.1 proves $\nu_p(u_p)=1$ by binomial expansion for primes $p\ge5$ with $p\nmid b$ and $p\mid\Delta=a^2+4b$. Lemma 2.1(v) gives rank $p$ under these hypotheses. [Sanna (2016), Lemma 2.1(v), p. 120, and Lemma 3.1, p. 121](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf#page=4)

Ballot assumes $Q\ne0$ and defines regularity of a prime locally by $p\nmid\gcd(P,Q)$. For regular $p\ge5$ dividing $P^2-4Q$, p. 267 gives rank exponent one. Here $p\nmid Q$ follows from regularity and the discriminant congruence, and p. 265 gives existence of rank for $p\nmid Q$. Ballot’s erratum corrects equation (2) for odd $p\nmid Q$ to give valuation zero off multiples of $\rho$ and $\nu_p(U_\rho)+\nu_p(n/\rho)$ on multiples. The rank-exponent statement on p. 267 remains in force. [Ballot (2019), pp. 265 and 267](https://www.fq.math.ca/Papers/57-3/ballot06162019.pdf#page=3) · [Erratum, p. 366](https://www.fq.math.ca/Papers/57-4/errata09212019.pdf)

At rank five the recurrence forces $5\nmid P$ and $5\mid P^2-4Q$, so $5\nmid Q$ and Ballot’s rule applies. The Fibonacci parameters $(1,-1)$ attain rank five with exponent one. These facts answer Chhabra and Garcia’s Problem 8.5 (journal Problem 24) even when the question is restricted to attainable ranks. The polynomial proof in the dossier gives the exact congruence $U_5\equiv5\pmod{25}$ over all integer coefficients. [Problem dossier](../../Problems/chhabra-garcia-2025-lucas-rank-exponent.md)
