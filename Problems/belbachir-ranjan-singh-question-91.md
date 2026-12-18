---
slug: belbachir-ranjan-singh-question-91
bibkey: belbachir2026sporadictotient
doi: null
url: https://arxiv.org/pdf/2610.36260v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result
---

# Unbounded sporadic multiplicities for a weighted totient equation

## Problem

Question 9.1 asks, “Is sup_c |F(c, α)| finite for each fixed α?”
It also asks, “Is |F(c, α)| governed by gcd(c, α) and the divisor
structure of α?” Here α is a positive integer, c is an integer, and
F consists of composite solutions of φ(n)=c+αS(n), with S(n) the sum
of φ(p) over the distinct prime divisors p of n. For each matched
modulus m ≥ 2 with φ(m)=α and c=−αS(m), the family mp for primes p
with p ∤ m is excluded. [Question 9.1, p. 17, and Theorems 4.2 and 4.4](https://arxiv.org/pdf/2610.36260v1)

## Motivation

The source's finite computations suggest a connection between large
multiplicities and divisibility of c by α. The universal lower-bound
construction makes that parameter restriction exact.
[Preregistration #45398](https://github.com/the-omega-institute/trureturing/issues/45398)

## Gap

Ordinary totient multiplicity results give many integers with equal φ
but do not impose a common S. The needed conclusion is unbounded joint
fibers, with c positive and divisible by α after applying the weighted
equation. Ford's 1999 Theorems 1–2 concern ordinary totient multiplicity.
[Ford, The number of solutions of φ(x)=m](https://arxiv.org/pdf/math/9907204)

## Route

The prime-counting lower bound from Chebyshev implies arbitrarily large
dyadic exponents j with at least 3j primes in (2^(j−1),2^j]. Otherwise
telescoping the consecutive dyadic counts would give a quadratic upper
bound in j for π(2^j), contrary to its exponential lower bound divided by j.

For fixed α and K, choose j with j−1 ≥ max(α,K,3). Write m=2^(j−1),
X=2^j, Q for the primes at most m, R for the primes in (m,X], and P
for the primorial of m. Each subset A of R gives the positive integer
n_A = BP (∏_{p∈A}p)(∏_{p∈R∖A}(p−1)), with B=αX².
Every prime factor of B and every prime factor of p−1 for p in R
belongs to Q. Hence the prime support is exactly Q∪A, giving distinct
integers for distinct subsets. Euler's formula gives the common totient
V=Bφ(P)∏_{p∈R}(p−1). The support sum is below X², so one of the at
most X² support-sum fibers has cardinality at least K, since
2^|R| ≥ X³ ≥ X²K.

If s is that common sum, c=V−αs is positive because V≥αX². It is a
multiple of α, so gcd(c,α)=α. All integers in the fiber are composite
and solve the equation. The matching equality forces c≤0 for α>0,
so every witness belongs to the exact sporadic set.

## Falsifier

A positive α and a finite K for which every positive multiple c of α
has fewer than K distinct sporadic composite witnesses would contradict
the conclusion. Each witness must satisfy the integer equation and the
matched-family exclusion with the same c and α.

## Evidence

The exact theorem has GID
`D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result`.

```lean
theorem result (α : ℤ) (hα : 0 < α) (K : ℕ) :
    ∃ c : ℤ, 0 < c ∧ α ∣ c ∧ (Int.gcd c α : ℤ) = α ∧
      ∃ W : Finset ℕ, K ≤ W.card ∧ ∀ n ∈ W, n ∈ F c α
```

The proof consumes
`D5/S3/Arith/Density/DyadicPrimeAbundance.exists_large_dyadicPrimes`
and `D5/S3/Arith/Factorization/TotientSupportSumFibers.exists_large_fiber`.
The source equation is expressed as a sum of integer casts of actual prime
totients. The proof of the positive-c exclusion uses nonnegativity of the
sum. Theorem 4.4 uses the bound φ(m) ≥ √(m/2) to prove finiteness for
each fixed pair (c, α). The construction is independent of that finiteness
proof. [Theorem 4.4 proof, printed p. 6](https://arxiv.org/pdf/2610.36260v1#page=6)

## Triage

`theorem`. The resolution is Proved for the negative answer to the uniform
finite supremum question. The first-freeze admission basis is
open-problem-resolution (#45398).

### What the settlement shows

- For every positive integer α, the finite-subset sizes in F(c,α) are
  unbounded even for c>0 with α∣c.
- Because gcd(c,α)=α throughout this restricted parameter range, any
  finite uniform bound based only on that gcd and the divisor structure
  of the fixed α is ruled out.
- K=0 is included. Taking any K≥1 yields actual nonempty witness sets.
- The counting estimate is a lower bound on witness multiplicity. The
  finer parameter dependence, exact multiplicity spectrum, and positive
  density of missing values in Question 9.2 remain open in this argument.
- Finiteness of the full F for individual c and α and the source's
  quantitative upper bounds are separate results. The proof of
  unboundedness does not require either result.

## ASSUMED-UNVERIFIED

Priority beyond the cited literature has not been verified.
