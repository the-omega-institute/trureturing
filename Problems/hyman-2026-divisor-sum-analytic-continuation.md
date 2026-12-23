---
slug: hyman-2026-divisor-sum-analytic-continuation
bibkey: hyman2026leadingdigits
doi: 10.48550/arXiv.2612.00707
url: https://arxiv.org/abs/2612.00707v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation
---

# Hyman's divisor-sum analytic-continuation question

## Problem

James M. Hyman asks in §9.3 of *Leading Digits of Divisor Sums: Explicit Oscillations and the Diophantine Discrepancy of d(n)* whether the formula can be analytically continued to complex \( k \). The source formulas are the fixed-mode Euler coefficient and finite-\( N \) main term in §3. [Hyman v1, §§3 and 9.3](https://arxiv.org/html/2612.00707v1#S9.SS3)

## Motivation

The dossier fixes the target domain and the publication claim needed for the question. It concerns the holomorphic Euler coefficient and the holomorphic finite-\( N \) main term on \(\operatorname{Re} k>0\), together with their agreement with the published real formulas for every positive real \( k \).

## Gap

The original proof works with positive real \( k \) and does not supply an analytic prime-product construction off the real axis.

## Route

For a fixed real frequency \( \tau \), write \( z=p^{-k}\) and use
\[
L_{p,a}(k)=\log(1-z^{a+1})-\log(1-z).
\]
On each smaller right half-plane the logarithmic factors are uniformly bounded by a prime-decaying majorant. After subtracting the constant one from each normalized local factor, the correction is summable over the primes. The resulting Euler product is holomorphic, the denominator \(1+i\tau k\) is nonzero on the domain, and multiplication by \(\exp(i\tau k\log N)\) preserves holomorphy. The real-axis geometric-sum and logarithm identities give the published Euler coefficient and main term.

## Evidence

The Lean theorem `D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation` proves holomorphy of the coefficient and finite-\( N \) main term on \(\operatorname{Re} k>0\), plus both positive-real agreement statements. Its source is [HymanDivisorSumAnalyticContinuation.lean](../D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.lean). The cited manuscript is James M. Hyman, arXiv:2612.00707v1, DOI [10.48550/arXiv.2612.00707](https://doi.org/10.48550/arXiv.2612.00707), §§3 and 9.3.

## Falsifier

A mismatch of the finite-\(N\) expression at any positive real \( k \) or failure of holomorphy of the proposed formula on \(\operatorname{Re} k>0\) would falsify the claim.

## Triage

The fixed-mode Euler coefficient and its finite-\( N \) rotated main term have the stated holomorphic continuation to \(\operatorname{Re} k>0\), with exact agreement on positive real \( k \). This dossier records that publication scope. It does not assert continuation of the error term, the simultaneous mode sum, a digit statistic, or a continuation through \( k=0\).

## ASSUMED-UNVERIFIED

Exhaustive literature priority remains unverified, including the unavailable unpublished prime-profile manuscript cited by Hyman.
