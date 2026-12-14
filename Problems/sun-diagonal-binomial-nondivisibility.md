---
slug: sun-diagonal-binomial-nondivisibility
bibkey: heyuan2024binomialconjectures
doi: null
url: https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf
triage: theorem
motivation_gids:
  - D5/S3/Arith/FactorialRatio/ElementaryCyclotomicGcd
---

# Sun’s diagonal binomial nondivisibility question

## Problem

In the remark after Theorem 1.9, He and Yuan ask whether, for every positive integer
$k\ge3$, there exists a positive integer $n$ such that

$$
((k-1)n+1)\nmid\binom{k^2n}{kn}.
$$

This is the diagonal $l=k\ge3$ case of the contrapositive of the second
implication in Sun’s Conjecture 1.10. [He–Yuan, printed p. 431](https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf#page=3) · [Source note](../Library/Combinatorics/heyuan2024binomialconjectures.md)

## Motivation

Kummer’s theorem translates the needed failure of divisibility into a strict bound on the number of carries. Choosing the divisor to be a prime power makes a bound at one prime sufficient. Related use of Kummer’s formula appears in the proof of the cyclotomic gcd bound. [ElementaryCyclotomicGcd](../D5/S3/Arith/FactorialRatio/ElementaryCyclotomicGcd.lean)

## Gap

He and Yuan’s Theorem 1.9 treats unequal parameters and its following remark isolates the diagonal. The literature screen reported in issue #44332 found conditional prime-power work and the stronger bounded coprimality question of OEIS A390107. It found no unconditional proof of the exact positive-witness statement in the sources inspected. [He–Yuan](https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf#page=3) · [OEIS A390107](https://oeis.org/A390107) · [Issue #44332](https://github.com/the-omega-institute/trureturing/issues/44332)

## Route

Set $x_t=(k-1)t+1$ for $1\le t\le k+1$. If every prime factor is at most $k+1$, delete one index of maximal valuation for each occurring prime. At most $1+\lfloor k/2\rfloor$ indices are deleted. For a prime $p$ with deleted index $i$, the $p$-part of each survivor $x_t$ divides $|t-i|$ since $p$ is coprime to $k-1$. The products of distances on each side divide $(i-1)!$ and $(k+1-i)!$ respectively, so the surviving product divides $k!$.

At least $\lceil k/2\rceil$ indices survive. Their product is at least that of the first $\lceil k/2\rceil$ terms. The identity $x_t=t(k+1-t)+(t-1)^2$ makes this initial product strictly greater than $k!$. Thus a prime $p>k+1$ divides some $x_t$, and $x_{k+1}=k^2$ forces $t\le k$.

For each positive multiple $e$ of $\varphi(k-1)$, set $n=(p^e-1)/(k-1)$. Euler’s theorem gives integrality and the divisor is $p^e>1$, so $n>0$. Since $n\equiv t\pmod p$, the low residues of $kn$ and $k(k-1)n$ are $t-1$ and $p-k$. Their sum is below $p$, so there is no first carry. The sum of the two addends is $k^2n<p^{e+1}$. Kummer’s formula leaves at most $e-1$ carries, which gives the strict valuation bound.

## Falsifier

A fixed integer $k\ge3$ for which $((k-1)n+1)\mid\binom{k^2n}{kn}$ for every positive $n$ would refute the assertion. A finite search for one $k$ cannot establish that universal divisibility.

## Evidence

The declaration `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.result` has type `claim`, the literal statement with $3\le k$, $0<n$, and natural-number nondivisibility. The proof uses the pinned `Nat.ModEq.pow_totient` and `Nat.factorization_choose'`. [Lean source](../D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.lean)

## Triage

### What the settlement shows

- Proved in Lean. The exact diagonal case for $k\ge3$ follows from the large prime factor and the missing first carry. The proof constructs a witness for every positive totient multiple using a single prime for each $k$. [SunDiagonalNondivisibility.result](../D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.lean)
- Published comparison. This fills the part singled out in He and Yuan’s remark. Their unequal-parameter theorem is a separate published result. [He–Yuan, printed p. 431](https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf#page=3)
- Outside the proved scope. OEIS A390107 asks for a size bound on $n$ and coprimality with the binomial coefficient. [OEIS A390107](https://oeis.org/A390107)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The citation search reported in issue #44332 was bounded. [Issue #44332](https://github.com/the-omega-institute/trureturing/issues/44332)
