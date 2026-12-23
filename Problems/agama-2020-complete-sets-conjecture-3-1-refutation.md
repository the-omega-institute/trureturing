---
slug: agama-2020-complete-sets-conjecture-3-1-refutation
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://arxiv.org/abs/1802.05124v2
triage: theorem
motivation_gids:
  - D5/S3/Analytic/PrimeProducts/DistinctPrimeFactorCountBound
---

# Refutation of Agama’s odd-prime-prefix conjecture

## Problem

For every positive odd $n$, let $H_n$ be the set of the first $n$ odd
primes in order, starting at $3$. Write $L_n=\sum_{p\in H_n}p$ and
$P_n=\prod_{p\in H_n}p$. In both arXiv versions of *Complete Sets*,
Conjecture 3.1 asserts that $L_n\mid P_n$, $L_n$ is prime, or
$\omega(L_n)=2$, where $\omega(L)=\sum_{p\mid L}1$ counts distinct prime
divisors. The 2020 journal article instead prints
$\Omega(L)=\sum_{p\parallel L}1$ in the third disjunct. With the usual
meaning of $p\parallel L$, this counts primes of exponent exactly one.
[arXiv v1, p. 5](https://arxiv.org/pdf/1802.05124v1#page=5) ·
[arXiv v2, p. 5](https://arxiv.org/pdf/1802.05124v2#page=5) ·
[Journal, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

## Motivation

Definition 3.1 says the product is an integer multiple of the sum. For
a prime prefix the product is squarefree, so any repeated prime factor
of the sum rules out completeness. The event in #37666 concerns the full
prefix ending at $163$ and uses the arXiv distinct-prime count.
[Agama source note](https://github.com/the-omega-institute/trureturing/blob/6c6f4b9d5e9a8cc7c476c72bbcf5294dd0ee2b18/Library/Asymptotics/agama2020completesets.md) ·
[Registered event](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7314167566)

## Gap

Labos Elemer’s 2002 OEIS A071148 gives the odd-prime-prefix sums. Robert
Israel’s linked table contains the relevant rows. The refutations follow
from these data, their factorizations and squarefreeness. A071149 records
the indices with prime sums. Meštrović studies sums of the first $2n$
primes starting at $2$, a different sequence.
[A071148](https://oeis.org/A071148) ·
[Israel’s table](https://oeis.org/A071148/b071148.txt) ·
[A071149](https://oeis.org/A071149) ·
[Meštrović, §1](https://arxiv.org/pdf/1804.04198#page=1)

## Route

The odd primes through $163$ are

```text
3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
157, 163
```

Sieve the odd integers from $3$ to $163$ by $3,5,7,11$, retaining those
four primes. Every composite in the range has a prime divisor at most
$\sqrt{163}<13$. The list has length $37$ and contains no omitted odd prime
up to its endpoint.

Adding the entries gives $L_{37}=2745=3^2\cdot5\cdot61$. The product
$P_{37}$ contains one factor of $3$, so $9\nmid P_{37}$ and hence
$L_{37}\nmid P_{37}$. The sum is composite and has three distinct prime
divisors. This refutes the preprint statement. For the printed journal
statement, $5$ and $61$ give two exponent-one primes, so the third
disjunct holds at $n=37$.

The following table checks every odd prefix through $37$. Each displayed
factor is prime by trial division through its square root. For any row,
completeness holds exactly when the factorization is squarefree and each
prime factor occurs by the indicated endpoint. The last two columns
record one satisfied disjunct where one exists.

| $n$ | Last prime | Sum and factorization | arXiv | Printed journal |
| ---: | ---: | :--- | :--- | :--- |
| 1 | 3 | $3$ | Prime | Prime |
| 3 | 7 | $15=3\cdot5$ | Complete | Complete |
| 5 | 13 | $39=3\cdot13$ | Complete | Complete |
| 7 | 19 | $75=3\cdot5^2$ | $\omega=2$ | None |
| 9 | 29 | $127$ | Prime | Prime |
| 11 | 37 | $195=3\cdot5\cdot13$ | Complete | Complete |
| 13 | 43 | $279=3^2\cdot31$ | $\omega=2$ | None |
| 15 | 53 | $379$ | Prime | Prime |
| 17 | 61 | $499$ | Prime | Prime |
| 19 | 71 | $637=7^2\cdot13$ | $\omega=2$ | None |
| 21 | 79 | $789=3\cdot263$ | $\omega=2$ | $\Omega=2$ |
| 23 | 89 | $961=31^2$ | None | None |
| 25 | 101 | $1159=19\cdot61$ | Complete | Complete |
| 27 | 107 | $1369=37^2$ | None | None |
| 29 | 113 | $1591=37\cdot43$ | Complete | Complete |
| 31 | 131 | $1849=43^2$ | None | None |
| 33 | 139 | $2125=5^3\cdot17$ | $\omega=2$ | None |
| 35 | 151 | $2425=5^2\cdot97$ | $\omega=2$ | None |
| 37 | 163 | $2745=3^2\cdot5\cdot61$ | None | $\Omega=2$ |

Thus $n=23$ is the least arXiv counterexample, and $37$ is the least
arXiv counterexample with at least three distinct prime divisors in its
sum. The least printed journal counterexample is $n=7$. There $75$ is
composite, $5^2$ fails to divide the product, and only $3$ has exponent
one. Reading the symbol $\Omega$ as the conventional count with
multiplicity would give $3$ at $n=7$ and $4$ at $n=37$. Both would refute
that reading.

One prefix refutes both source editions under their printed definitions.
The first $93$ odd primes end at $491$ and sum to
$21035=5\cdot7\cdot601$. This sum is composite and has three distinct
prime divisors, each of exponent one. The factor $601$ exceeds the
endpoint, so the sum fails to divide the prefix product.
[Further witness in #37666](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7314898029)

## Falsifier

For the arXiv claim, one odd prefix with all three disjuncts false
suffices. A failure in the sieve, prefix sum, factorization or
divisibility check would invalidate the corresponding witness. A
smaller witness would contradict the finite table and hence the
minimality assertion for that edition.

## Evidence

Independent trial division checked the list, all table rows and all
three alternatives. A two-thread Lean 4.35 replay formalized each
prefix as the natural primes up to the stated endpoint with $2$
excluded. It checked the arXiv witnesses, the smaller cases for its
least witness, and the printed journal claims at and below $n=7$ and
at $n=37$. The divisibility bridge transports natural divisibility to
the integer-multiplier definition. The endpoints use `propext`,
`Classical.choice` and `Quot.sound`.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7315297072)

## Triage

**Refuted** in both arXiv versions and under the journal’s printed
definition. Agama posed the conjecture. The coordinating Codex session
computed the $n=37$ candidate for #37666 before the forecasts. The
independent verification and the earlier OEIS data both support the
finite arithmetic. The interval-counting conjecture is treated in its
own issue.
[#37666](https://github.com/the-omega-institute/trureturing/issues/37666) ·
[#37647](https://github.com/the-omega-institute/trureturing/issues/37647)

## ASSUMED-UNVERIFIED

Priority for explicitly publishing either refutation remains
unverified. The literature comparison covers the cited sources and
bounded searches of MathDB and bibliographic indexes. The argument
classifies the checked finite range.
