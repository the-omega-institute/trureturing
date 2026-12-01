---
slug: chhabra-garcia-2025-lucas-rank-exponent
bibkey: chhabragarcia2025matricialdimensiontwo
doi: 10.48550/arXiv.2506.11554
url: https://arxiv.org/abs/2506.11554v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FibonacciRank.fibonacci_rank_dvd_prime_bound
---

# Problem 8.5 (journal Problem 24) on Lucas ranks and rank exponents

## Problem

Chhabra and Garcia ask, “For each prime $p$ and $n,k\ge1$, is there a Lucas sequence such that $\rho(p)=n$ and $\nu_p(U_{\rho(p)})=k$?” Equation (2.1) gives the integer recurrence $U_0=0$, $U_1=1$, and $U_{j+2}=P U_{j+1}-Q U_j$. Section 4 defines $\rho(p)$ as the least $j\ge2$ with $p\mid U_j$, when it exists. The paper uses $\nu_p(0)=\infty$, so a finite exponent requires $U_n\ne0$. The wording is the same in preprint Problem 8.5 and journal Problem 24. [Equation (2.1), p. 3](https://arxiv.org/pdf/2506.11554v1#page=3) · [§4, p. 5](https://arxiv.org/pdf/2506.11554v1#page=5) · [Preprint PDF p. 15](https://arxiv.org/pdf/2506.11554v1#page=15) · [Journal p. 660, author-hosted copy](https://stephangarcia.sites.pomona.edu/PAPERS/NSRM3.pdf#page=15)

## Motivation

The Fibonacci sequence is the Lucas sequence at $(P,Q)=(1,-1)$. The Fibonacci rank bound reflects restrictions at fixed primes. The question asks whether allowing both integer coefficients removes all restrictions on a prescribed rank and exponent. [Issue #36952](https://github.com/the-omega-institute/trureturing/issues/36952)

## Gap

A counterexample at an attainable rank must exhibit the rank and rule out the prescribed exponent for every pair of integer coefficients. The exclusion must cover vanishing terms because the source allows degenerate parameters.

## Route

Let $S=P^2+Q$. The recurrence gives $U_2=P$, $U_3=P^2-Q$, $U_4=P(P^2-2Q)$, and

$$
U_5=P^4-3P^2Q+Q^2=S^2-5P^2S+5P^4.
$$

Thus $5\mid U_5$ exactly when $5\mid S$. Rank five additionally requires $5\nmid P$. Conversely, under those two congruences, $U_2,U_3,U_4$ reduce to $P,2P^2,3P^3$ modulo five, all nonzero. At rank five, $U_5\equiv5P^4\equiv5\pmod{25}$.

The recurrence depends only on the coefficient residues modulo 25. Among the 625 ordered pairs, 500 have $5\nmid U_5$, 100 have rank five with $U_5\equiv5\pmod{25}$, and 25 have $P\equiv Q\equiv0\pmod5$ with rank two and $U_5\equiv0\pmod{25}$. The last group describes a congruence on $U_5$ and includes both zero and nonzero integer values.

## Falsifier

The triple $(p,n,k)=(5,5,2)$ falsifies the universal assertion. For $(P,Q)=(1,-1)$ the terms through index five are $0,1,1,2,3,5$. This realizes rank five and exponent one. At every rank-five pair the residue of $U_5$ modulo 25 also excludes $U_5=0$.

## Evidence

`D5.S3.Arith.Recurrence.ChhabraGarciaLucasRankRefutation.result` proves the literal `¬ claim` by the exact residue identity over the integers. `HasRank` uses `IsLeast` on the set of divisible indices from two onward. The claim uses Mathlib's `padicValInt` with an explicit nonzero guard, because Mathlib assigns zero a default natural value. The modulo-25 enumeration applies the recurrence at every pair of residues.

## Triage

### What the settlement shows

The rank can occur with exponent one, and every realization of that rank has exponent one. Problem 8.5 ties a positive answer to a construction of dimension-two realizable semigroups. The refutation removes unrestricted rank–exponent prescription as a premise for that construction. Theorem 4.1 applies to the ranks and exponents of actual sequences. [Part III, v1, §4 and Problem 8.5](https://arxiv.org/pdf/2506.11554v1)

Sanna uses the polynomial $X^2-aX-b$ with coprime $a,b$ and a nondegenerate sequence ($b\ne0$ and the ratio of the two roots is not a root of unity). Lemma 3.1 gives $\nu_p(u_p)=1$ for a prime $p\ge5$ with $p\nmid b$ and $p\mid\Delta=a^2+4b$. Under these hypotheses Lemma 2.1(v) identifies the rank as $p$. The substitution $(a,b)=(P,-Q)$ identifies $\Delta$ with $D=P^2-4Q$ and applies in particular to the Fibonacci witness $(P,Q)=(1,-1)$. [Sanna (2016), Lemma 2.1(v), p. 120, and Lemma 3.1, p. 121](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf#page=4)

Ballot takes $Q\ne0$ and defines a regular prime by $p\nmid\gcd(P,Q)$. On p. 267 he states that a regular prime $p\ge5$ dividing $D$ has rank exponent one. On p. 265 he notes that primes $p\nmid Q$ have a rank and that a regular prime dividing $Q$ has none. At rank five, the congruences above give $5\nmid P$ and $5\mid D$ because $D\equiv P^2+Q\pmod5$. They force $5\nmid Q$, so Ballot applies without global coprimality or a nondegeneracy assumption. The negative answer to the universal question and the counterexample at an attainable rank are applications of this prior theory. The direct proof records the exact residue modulo 25. Ballot’s erratum corrects the general lifting formula in equation (2) to use $\nu_p(U_\rho)+\nu_p(j/\rho)$ on multiples of $\rho$ for odd $p\nmid Q$, and leaves the p. 267 statement intact. [Ballot (2019), pp. 265 and 267](https://www.fq.math.ca/Papers/57-3/ballot06162019.pdf#page=3) · [Erratum, p. 366](https://www.fq.math.ca/Papers/57-4/errata09212019.pdf)

### The pattern at other primes

For odd $p$, the attainable ranks are $p$ and the divisors at least two of $p-1$ or $p+1$. At rank $p$ for $p\ge5$ the only exponent is one. All other attainable ranks, including ranks two and three at $p=2$, admit every positive finite exponent.

If $p\mid P$, the rank is two and $P=p^k$, $Q=1$ attains every finite $k\ge1$. If $p\nmid P$ and $p\mid Q$, then $U_j\equiv P^{j-1}$ for $j\ge1$, so the rank is undefined. The remaining cases have $p\nmid PQ$.

For odd $p$, put $D=P^2-4Q$. When $p\mid D$, the characteristic polynomial has a repeated nonzero root $a$ modulo $p$ and $U_j\equiv ja^{j-1}$. The rank is $p$. For $p\ge5$, the binomial identity

$$
2^{p-1}U_p=\sum_{\substack{1\le j\le p\\ j\text{ odd}}}
   \binom{p}{j}P^{p-j}D^{(j-1)/2}
$$

gives $2^{p-1}U_p\equiv pP^{p-1}\pmod{p^2}$. The intermediate binomial coefficients are divisible by $p$ and the final discriminant power contains $p^2$. Therefore the exponent is one, attained by $(P,Q)=(2,1)$, for which $U_j=j$. At $p=3$, $(1,1-3^k)$ realizes rank three and exponent $k$ through $U_3=P^2-Q$. At $p=2$ the possible ranks are two and three by the recurrence modulo two. The choice $(1,1-2^k)$ realizes rank three and exponent $k$.

For odd $p$ and $p\nmid DQ$, the distinct nonzero roots $\alpha,\beta$ of the characteristic polynomial have ratio of order $n=\rho(p)$ by $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$. The order divides $p-1$ for split roots and $p+1$ for conjugate roots. Each divisor $n>2$ of $p-1$ occurs by using roots $r,1$ for $r$ of order $n$. Each divisor $n>2$ of $p+1$ occurs by using roots $\alpha,\alpha^p$ in $\mathbb F_{p^2}$, because $\alpha\mapsto\alpha/\alpha^p$ has image the full norm-one group. The sum $P$ and product $Q$ are in $\mathbb F_p$, and $P\ne0$ since the order exceeds two.

At such a pair write $c=\alpha^n=\beta^n$. With $P$ fixed, differentiating the root formula gives
$$
\frac{\partial U_n}{\partial Q}=-\frac{ncP}{QD}\ne0\pmod p .
$$
Indeed, $\alpha'=-1/(\alpha-\beta)$ and $\beta'=1/(\alpha-\beta)$ follow from the characteristic polynomial. The derivative of its denominator contributes zero at $U_n=0$. For a lift with $p^j\mid U_n$, changing $Q$ by $t p^j$ adds $t p^j(\partial U_n/\partial Q)$ modulo $p^{j+1}$. Exactly one $t\bmod p$ raises divisibility, while the other choices give exact exponent $j$. Iterating supplies every positive finite exponent at each such rank with the rank fixed by reduction modulo $p$. The repeated-root valuation for $p\ge5$ is classical in the nondegenerate domain. [Murru and Sanna, Theorem 1.5 and Lemma 2.7](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1025.pdf) · [Library note](../Library/RecurrenceAlgebraic/murrusanna2018kregularity.md)

## ASSUMED-UNVERIFIED

The Lean result covers the universal refutation at $(5,5,2)$. The all-prime classification above is a separate mathematical argument without a Lean implementation here. The checked preprint and journal versions state the same question. The reference search was bounded to accessible sources and gives no claim about unindexed answers or corrections. [ArXiv version history](https://arxiv.org/abs/2506.11554) · [Journal DOI](https://doi.org/10.1080/00927872.2025.2537271)
