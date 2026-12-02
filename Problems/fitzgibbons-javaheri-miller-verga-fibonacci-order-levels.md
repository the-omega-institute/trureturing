---
slug: fitzgibbons-javaheri-miller-verga-fibonacci-order-levels
bibkey: fitzgibbonsjavaherimillerverga2025dynamics
doi: 10.1080/00150517.2025.2515497
triage: theorem
motivation_gids:
  - D5/S3/Arith/FibonacciRank
---

# Pairwise coprime integers at each Fibonacci fixed-point order

## Problem

For every integer $k\ge1$, does there exist an infinite set of positive integers whose members first reach a fixed point of the Fibonacci order-of-appearance map at iteration $k$ and whose distinct members are pairwise coprime? An initial fixed point has order zero. [Author PDF, version 50g](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/FixedPointFibPaper_SMALL2023_ver50g.pdf) · [Journal DOI](https://doi.org/10.1080/00150517.2025.2515497)

## Motivation

The Fibonacci order of appearance $z(n)$ is the least positive $d$ such that $n\mid F_d$. The sets of positive integers classified by the first fixed-point step describe the dynamics of iterating $z$.

## Gap

The infinitude of an order level allows common prime factors among its members. The question asks for an infinite subset in which every two distinct elements are coprime.

## Route

For odd $n$, the quintuple-index identity writes $F_{5n}=5F_n(5F_n^2(F_n^2-1)+1)$. At $n=5^d$ with $d\ge1$, a prime factor of the last factor has rank $5^{d+1}$, a fixed point. The differing ranks give infinitely many order-one primes. For a prime $r>5$ of positive order, the least prime divisor of $F_r$ has rank $r$ and order one more than $r$. Its rank recovers $r$, so each lift preserves infinitude.

A separate deduction uses Theorem 2.4 and Carmichael’s primitive-divisor theorem at indices above 12. The elementary construction uses the quintuple-index identity, Cassini’s identity and least-zero divisibility. [Author PDF, version 50g](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/FixedPointFibPaper_SMALL2023_ver50g.pdf)

## Falsifier

A positive order $k$ at which every pairwise coprime subset of the level is finite would give a negative answer.

## Evidence

`D5/S3/Arith/Primes/FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order` gives the infinite pairwise coprime set. `D5/S3/Arith/Primes/FibonacciPrimeLevels.prime_level_infinite` proves the prime strengthening. [Library note](../Library/RecurrenceAlgebraic/fitzgibbonsjavaherimillerverga2025dynamics.md)

## Triage

Theorem.

### What the settlement shows

There are infinitely many primes at every positive order, so one can take the prime level itself as the witness set. The construction sorts by first fixed-point time and does not impose a prescribed terminal fixed point. [Blueprint](../Blueprint/D5/S3/Arith/Primes/FibonacciPrimeLevels.md)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The scoped search by title, DOI, fixed-point order and coprimality located the authors’ level-infinitude result and their use of primitive divisors.
