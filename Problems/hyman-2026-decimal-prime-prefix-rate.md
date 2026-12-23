---
slug: hyman-2026-decimal-prime-prefix-rate
bibkey: hyman2026leadingdigitsprimes
doi: 10.48550/arXiv.2612.00674
url: https://arxiv.org/pdf/2612.00674v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent
---

# Hyman’s convergence rate for the first two digits of primes

## Problem

James M. Hyman asks in §6.1, item 4, “Extend the theory to $k$-digit blocks: what is the convergence rate for the first two digits of primes [1]?” [Hyman v1, p. 22](https://arxiv.org/pdf/2612.00674v1#page=22) · [Versioned question](https://arxiv.org/html/2612.00674v1#S6.I1.i4)

## Motivation

Cutoffs within a decade sample different fractions of the current prefix block. A quantitative result describes the dependence on the cutoff and the signed rate at exact powers of ten.

## Gap

Hyman’s review attributes all-block limiting laws and an $O(1/\log p_n)$ proximity estimate to Ohkubo and Strauch. The question here concerns the explicit two-term band at inclusive real cutoffs, together with its decade coefficient. [Hyman §1.3](https://arxiv.org/html/2612.00674v1#S1.SS3) · [Ohkubo–Strauch](https://doi.org/10.1515/udt-2016-0003)

## Route

Let $k\ge1$, $q=10^{k-1}$, and $q\le a<10^k$. Write $\pi_a(N)$ for the number of primes $p\le N$ with at least $k$ digits and leading block $a$. The denominator $\pi(N)$ counts all primes through $N$. The alternative denominator counts primes with at least two digits and equals $\pi(\lfloor N\rfloor)-4$ for $N\ge7$.

For real $N\ge10^{19}$, put $K=\lfloor\log_{10}N\rfloor$, $s=N/10^K$, $\alpha=a/q$, $\beta=(a+1)/q$, $\delta=1/q$, $u=\max(\alpha,\min(\beta,s))$, and $B=\beta\log\beta-\alpha\log\alpha$. The frozen `riemannHypothesis : RiemannHypothesis` in `D5.S3.Zeros.GRH` supplies the RH argument of the Schoenfeld bound for Chebyshev $\psi$ at $x\ge5000$. The resulting $\psi$ bound feeds the strict count estimates at half-open cell endpoints and the inclusive estimate for the denominator. Integrating over the earlier cells and the clipped cell gives the mass and the centered first moment.

## Falsifier

A valid block and inclusive real cutoff $N\ge10^{19}$ whose ratio violates the strict remainder below would refute the band. At a prime cutoff the numerator includes the prime precisely when its digits meet the prefix condition.

## Evidence

For every integer $10\le a\le99$, the inclusive all-primes ratio at powers of ten has the exact rate

$$
\left|\frac{\pi_a(10^j)}{\pi(10^j)}-\frac1{90}\right|\sim\frac{|c_a|}{j}
\quad (j\to\infty,\ j\in\mathbb N),\qquad
c_a=\frac1{90}\left(2+\frac19-
\frac{(a+1)\log(a+1)-a\log a}{\log10}\right)\ne0.
$$

Here the numerator counts primes through the real cutoff whose first two decimal digits are $a$. There is no common constant limit as the cutoff tends to infinity through all real cutoffs or all integers. The exact cluster intervals below describe this dependence. The separate test-base optimization sentence of item 4 concerns a different question. [Hyman v1, §6.1 item 4](https://arxiv.org/html/2612.00674v1#S6.I1.i4)

**Uniform bands and cutoff dependence.**

With

$$
P_a(s)=\frac{\delta/9+u-\alpha}{s},\qquad
\Phi_a(s)=\frac{(\delta/9)(\log s+(10/9)\log10)-B/9+u\log(s/u)-\alpha\log(s/\alpha)}{s\log10},
$$

the absolute deviation of $\pi_a(N)/\pi(N)$ from $P_a(s)+\Phi_a(s)/K$ is strictly less than $15/(K\log10)^2<3/K^2$. The same strict band holds with the alternative denominator for every $k\ge1$. Both denominators $D(N)$ satisfy $1\le (\log N/N)D(N)$, $D(N)>0$ and the centered-moment remainder in $\log N$ is strictly below $12/(\log N)^2$. The numerator keeps its original prefix condition for both denominators, including matching one-digit primes when $k=1$.

At $N=10^j$ the ratio tends to $1/(9q)$ and its signed deviation multiplied by $j$ tends to

$$
c_a=\frac1{9q}\left(k+\frac19-\frac{(a+1)\log(a+1)-a\log a}{\log10}\right)\ne0 .
$$

The baseline and signed limit hold with either denominator for every $k\ge1$. The absolute deviation from the baseline is asymptotic to $|c_a|/j$ with the all-primes denominator. For $k=2$ the baseline is $1/90$, and the formal result gives the absolute equivalent from $1/90$ for both denominators. Over arbitrary real or integer cutoffs both denominators give the exact cluster interval $[1/(9a),10/(9(a+1))]$. For example, prefix 10 has limit $1/90$ along powers of ten and $10/99$ along $11\cdot10^j$.

[Planning issue](https://github.com/the-omega-institute/trureturing/issues/40478) · [Strict band](../Blueprint/D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.md) · [Cluster sets](../Blueprint/D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.md)

Four-slot registration remains open for 35 public results in the four decimal-prefix modules and 9 supporting theorems in DigitCounts and ConditionalBand. [Registration exceptions](https://github.com/the-omega-institute/trureturing/issues/40478#issuecomment-7454098404)

## Triage

The decimal prime-rate question is proved. The typed resolution records the two-digit all-primes decade rate and its explicit nonzero coefficient.

## ASSUMED-UNVERIFIED

The priority of the explicit uniform band and signed coefficient remains unverified outside the literature search recorded in #40478.
