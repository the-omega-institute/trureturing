---
slug: somos-a115047-prime-divisibility
bibkey: somos2014a115047
doi: null
url: https://oeis.org/A115047
triage: theorem
motivation_gids:
  - D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result
---

# Somos’s prime-divisibility conjecture for OEIS A115047

## Problem

The COMMENTS field of OEIS A115047, revision 70, attributes this conjecture to Michael Somos.

> I conjecture that a(n) is divisible by n if n is a prime.

The sequence starts at $n=3$ with $a(3)=1$. For $n>3$ the defining recurrence sums from $i=1$ through $n-3$. [OEIS A115047](https://oeis.org/A115047) · [Source note](../Library/RecurrenceAlgebraic/somos2014a115047.md)

## Motivation

The conjecture asks whether every prime in the published domain divides the corresponding normalized Weil–Petersson volume coefficient.

## Gap

The OEIS comment gives no prime exception. The cited papers supply the initial value and recurrence. The literature screen for #43866 found no settlement of Somos’s assertion in the inspected sources. [Bertoldi et al., Equation (2.27)](https://arxiv.org/pdf/hep-th/0405117v3#page=14) · [Alexandersson and Jordan, Theorem 34](https://arxiv.org/pdf/1805.09778#page=17)

## Route

Lean defines the initial value and recurrence over the rationals, with both recursive indices strictly below $n$. The claim states that for each prime $n\ge 3$ there is an integer $k$ with $a(n)=nk$, where the product is taken in the integers and cast to the rationals. At $n=3$ this would imply $1=3k$ in the integers, which is impossible.

## Falsifier

An integer $k$ satisfying $1=3k$, or a source restriction excluding index $3$ from the quoted assertion, would invalidate the refutation.

## Evidence

The Lean theorem `result : ¬ claim` uses `Nat.prime_three` and the base equation of the recurrence. Its axiom closure is `propext`, `Classical.choice`, and `Quot.sound`. [Lean module](../D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.md)

## Triage

This Tier 1 result, preregistered in #43866, refutes the quoted assertion at its first index.

For the amended range of primes $p>3$, write $a(p)=v_p$, where $a$ is the OEIS sequence and $v$ is the sequence in Equation (16). Theorem 36 identifies $v_{n+3}$ with a finite border-strip decomposition count. Together with $v_3=1$, this gives integrality at every index of the recurrence. After multiplying Equation (16) at $p$ by $2(p-1)$, every summand is an integer multiple of $\binom{p}{i+1}$. The range $1\le i\le p-3$ gives $2\le i+1\le p-2$, so each binomial coefficient is divisible by $p$. Since $2(p-1)$ is coprime to $p$, it follows that $p\mid a(p)$. This is a paper deduction. [Alexandersson and Jordan, Equations (16)–(17) and Theorem 36](https://arxiv.org/pdf/1805.09778#page=17)

## ASSUMED-UNVERIFIED

The literature screen is bounded to the inspected OEIS revision, the cited recurrence and enumeration papers, and the indexed searches recorded for #43866.
