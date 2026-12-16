---
slug: defranco-2026-twin-prime-analogue
bibkey: defranco2026on
doi: null
url: https://arxiv.org/abs/2612.20192v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Primes/ShevelevConjectureForty.count_before_double_pos
---

# DeFranco’s twin-prime analogue question

## Problem

Section 5.2 asks for a twin-prime analogue in every successive sieve interval
and asks which inputs make the Boolean prime indicator one. The quantifiers
are every list of integers \(k_1,\ldots,k_m>1\) with \(m\ge2\), allowing
repetitions, and every integer stage \(i\ge1\).

Let \(S_1=\{k_1,\ldots,k_m\}\), \(M_0=1\), \(M_1=\prod_{j=1}^m k_j\),
\(A_1=[1,M_1]\setminus S_1\) and \(B_1=A_1\setminus\mathbb{N}S_1\),
where \(\mathbb{N}S\) consists of the positive integer multiples of elements
of \(S\). For each positive stage use
\[
M_{i+1}=M_i\prod_{b\in B_i}b,\qquad
A_{i+1}=\{b+rM_i:b\in B_i,\ 0\le r<M_{i+1}/M_i\},\qquad
B_{i+1}=A_{i+1}\setminus\mathbb{N}(B_i\setminus\{1\}).
\]
The translation index is integral. The sought primes satisfy
\(p\in A_i\cup A_{i+1}\), \(q\in A_{i+1}\), and admit positive
integers \(r,t_1,t_2\) with \(p=rM_1-t_1\), \(q=rM_1+t_2\),
\(t_2-t_1<M_1\), \(t_2\notin\mathbb{N}S_1\) and
\(M_1-t_1\notin\mathbb{N}S_1\). The paper’s interval convention
tests \(q\in[M_i,M_{i+1}]\). The preregistered conclusion puts both
primes in \(B_{i+1}\) and gives \(M_i<p<q<M_{i+1}\). In particular
\(\overline h_i(k_1,\ldots,k_m)=1\) for every input in the stated range.
[Original §5.2](https://arxiv.org/html/2612.20192v1#S5.SS2) ·
[Preregistration #44797](https://github.com/the-omega-institute/trureturing/issues/44797)

## Motivation

A dyadic window can contain a prime even before the recursive sieve is
considered. The frozen motivation lemma gives a precise example at a
window ending just before twice a prime. The problem asks for two primes
that also survive the same new sieve stage and fit a specified arithmetic
center. The motivation declaration supplies context. The proof uses pinned
Mathlib’s Bertrand theorem directly.

## Gap

Prime existence in two dyadic windows must be transferred to the next
survivor set and to a common multiple of the initial modulus. The proof
also needs the initial modulus-four case, where the general fourfold
growth bound does not hold.

## Route

A positive representative coprime to the current modulus survives.
Induct using the positive representative \((x-1)\bmod M_i+1\) and
divisibility of every excluded factor into the next modulus.
In particular \(M_i-1\) survives and \(M_{i+1}\ge M_i(M_i-1)\).
Above modulus four, apply Bertrand at \(M_i\) and \(2M_i\). The two
primes exceed each positive factor used to build \(M_{i+1}\), so they
survive. Divisibility \(M_1\mid M_i\) gives the intervening multiple
\(2M_i\) of \(M_1\). Take \(r=\lfloor q/M_1\rfloor\), then use
the two congruences modulo each seed to prove the signed exclusions.
At modulus four the list is \([2,2]\), the stage is 1, and
\(M_2=12\). The pair \((5,11)\) has witness \((2,3,3)\).

## Falsifier

An admissible list and positive stage for which every candidate pair fails
membership, primality, or the signed witness conditions refutes the
existential conclusion. A case in which the exact sieve has modulus four
but fails the special-case calculation would invalidate the stated route.

## Evidence

The Lean result is
`D5/S3/Arith/Primes/DeFrancoTwinPrimeAnalogue.exists_twin_prime_analogue`.
It proves the strict-interior existential and the Boolean equality for the
paper’s second-coordinate convention. Since both witnesses lie strictly
inside the interval, the prime indicator equals one when interval membership
is required for both primes as well. The witness uses integer subtraction.
The Blueprint attaches one proved resolution claim to that declaration.

## Triage

Tier 1. The positive-representative invariant and the survivor
\(M_i-1\) explain the available growth. The dyadic argument needs
\(M_i\ge5\) and the modulus-four calculation covers the remaining
admissible case. Dropping primality from the constructed pair also gives
the same value for the paper’s nonprime pair indicator. For seeds \([2,3]\), the displayed definition admits
\((7,17)\) with witness \((2,5,5)\), so the ordinary twin-prime
specialization sentence fails as written. The proposed additional
prime-only sieving step is a different construction.

## ASSUMED-UNVERIFIED

Search coverage and global priority remain unverified. Publication
requires the current frozen declaration and integrated Scribe binding
for the resolution claim.
