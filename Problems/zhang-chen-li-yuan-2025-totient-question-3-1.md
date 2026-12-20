---
slug: zhang-chen-li-yuan-2025-totient-question-3-1
bibkey: zhang2025representation
doi: 10.48550/arXiv.2502.18252
url: https://arxiv.org/pdf/2502.18252v1#page=14
triage: theorem
motivation_gids:
  - D5/S3/Arith/Factorization/ZhangTotientQuotient.result
---

# Positive rational representations by totients of squares

## Problem

Zhang, Chen, Li and Yuan ask in §3, Question 3.1 of v1 whether every
$q\in\mathbb Q_{>0}$ can be written as
$\varphi(m^2)^3/\varphi(n^2)^5$ with $m,n\in\mathbb N$. Page 1 defines
$\mathbb N$ as the positive integers. The claim quantifies over all positive
rational inputs and both witnesses must be positive. [Original question](https://arxiv.org/pdf/2502.18252v1#page=14) · [Preregistration #44096](https://github.com/the-omega-institute/trureturing/issues/44096)

## Motivation

Theorem 1.1 establishes representability with exponent one in the
numerator. Question 3.1 asks for the pair of exponents three and five,
which has distinct valuation constraints on the two witness supports.

## Gap

The exclusive support is determined by valuation parity. At each of its
primes the residual exponent must also be divisible by three and at least
three. Selecting auxiliary primes independently by an unbounded
progression theorem can introduce new predecessor factors above the cutoff.

## Route

Use descending valuation parity to set the exclusive support $T$. Choose
a finite common support $C$ containing the remaining primes of the input
and closed under prime predecessor factors together with $T$. Reduced
Chinese-remainder classes supply independent corrections modulo three.
At the coordinate two, the classes $3,9\bmod 16$ give predecessor
valuations one and three. In each class use at most two correction primes
in the same interval $(L,2L)$ above all prescribed primes. Every prime
factor of a correction predecessor is then below $L$.

Write $H=\prod_{t\in T}(t-1)$, $K=\prod_{r\in C}(r-1)$ and
$d_p=v_p(q)-3v_p(H)+2v_p(K)$. At an exclusive prime solve
$3(2u-1)=d_p$ with $u>0$. At a common prime solve
$6u-10w+2=d_p$ with $u,w>0$. Prime factorization then gives equality.

## Falsifier

A positive rational with no positive witnesses would refute the result.
For the construction, a correction prime whose predecessor has a prime
factor outside the proposed closed support, or a residual outside its
required parity, divisibility or positivity range, would invalidate the
corresponding step.

## Evidence

The designated Lean theorem `result` has the exact quotient statement
with both witnesses positive. Its proof consumes
`representWithNestedSupport`, which additionally ensures
$n.\mathrm{primeFactors}\subseteq m.\mathrm{primeFactors}$. The dyadic
input is unconditional and uses the pinned Mathlib residue-class boundary
theorem and Fourier analysis. [Lean source](../D5/S3/Arith/Factorization/ZhangTotientQuotient.lean) · [Dyadic input](../D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes.lean)

## Triage

The answer is affirmative. The stronger support inclusion refers to the
prime factors of the witness integers $m,n$.

## ASSUMED-UNVERIFIED

The v1 primary text and the distinction from Theorem 1.1 and Fact 3.5
were checked. The bounded source audit located no exact prior solution.
Live follow-up citation coverage and publication priority remain
unverified.
