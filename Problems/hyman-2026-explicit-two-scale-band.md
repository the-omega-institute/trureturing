---
slug: hyman-2026-explicit-two-scale-band
bibkey: hyman2026leadingdigitsprimes
doi: 10.48550/arXiv.2612.00674
url: https://arxiv.org/pdf/2612.00674v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.strict_band
---

# Hyman's explicit two-scale band for leading digits of primes

## Problem

James M. Hyman asks in §6.1, Open Problem 1, whether explicit prime-counting estimates give a uniform constant \(C\) and hence a certified band \(P_d(\eta)+\Phi_d(\eta)/K\pm C/K^2\) for every \(N\ge 10^{19}\). The coefficients are those of Theorem 2.1 and equations (2)–(4). [Hyman v1, p. 22](https://arxiv.org/pdf/2612.00674v1#page=22)

For a real cutoff \(N\), let \(K=\lfloor\log_{10}N\rfloor\) and \(\eta=N/10^K\). Here \(\pi_d(N)\) counts primes at most \(N\) with decimal leading digit \(d\), and \(\pi(N)\) counts all primes at most \(N\). Both counts include a prime equal to \(N\).

## Motivation

A uniform constant makes the second-order expansion a numerical bound at each cutoff, including cutoffs inside a decade and at the transition to the next decade.

## Gap

Theorem 2.1 leaves the constant in the uniform \(O(K^{-2})\) remainder unspecified. Corollary 3.2 treats decade endpoints. Issue #38498 preregisters an explicit band and records the stronger bound. An earlier issue, #38355, preregisters the same published question with \(C=2\) and reports a scratch Lean proof for that constant. Its canonical replay remains unverified. [Preregistration #38498](https://github.com/the-omega-institute/trureturing/issues/38498) · [Earlier preregistration and scratch result #38355](https://github.com/the-omega-institute/trureturing/issues/38355#issuecomment-7360519517)

## Route

The frozen `D5.S3.Zeros.GRH.riemannHypothesis` supplies the hypothesis of Schoenfeld's explicit Chebyshev estimate. It yields \(|\psi(x)-x|\le(7/8)\sqrt{x}(\log x)^2\) for \(x\ge5000\). The proof transfers this estimate to \(\theta\), then uses Abel summation to estimate the inclusive denominator and the complete and partial leading-digit intervals.

On rescaling by \(N\), the zeroth and first moments of the digit indicator recover the printed coefficients. The second logarithmic moment bounds the integral remainder, and an explicit conversion from \(\log N\) to \(K\log10\) controls the change of expansion parameter. The quotient estimate gives a strict error smaller than \(15/(K\log 10)^2\). The inequality \(\log 10>2.3\) also gives the strict band with \(C=3\).

## Falsifier

The settlement would fail if a real cutoff \(N\ge10^{19}\) and a digit \(1\le d\le9\) gave an error at least \(15/(K\log 10)^2\) with the printed coefficients and inclusive counts. The coefficient comparison applies on \(1\le\eta<10\), including each integer significand. At an exact power of ten, the new decade gives \(\eta=1\).

## Evidence

`Hyman.strict_band` proves
\[
\left|\frac{\pi_d(N)}{\pi(N)}-P_d(\eta)-\frac{\Phi_d(\eta)}{K}\right|<\frac{15}{(K\log 10)^2}
\qquad\text{and}\qquad
\left|\frac{\pi_d(N)}{\pi(N)}-P_d(\eta)-\frac{\Phi_d(\eta)}{K}\right|<\frac{3}{K^2}.
\]
for every real \(N\ge10^{19}\) and all nine digits. The compiled statement ID is `sha256:b4dde561ef20447bdc77aa809ac1d947dca4647763cfe904ec994bd680f89b83`. Its axiom closure is `Classical.choice`, `Quot.sound`, and `propext`. [Lean endpoint](../D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.lean) · [Blueprint](../Blueprint/D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.md)

The four-slot registration audit remains outstanding for 24 declarations. The linked audit records the missing owner mirrors, compiled source selections, enrolled-template bindings and evidence. [Registration audit in #38498](https://github.com/the-omega-institute/trureturing/issues/38498#section-39-registration-audit)

## Triage

- **Proved.** Tier 1, `theorem`, resolution `proved`. The endpoint has `proof_shape: content` and `admission_basis: open-problem-resolution`. Expanding the conditional band exposes the digit-interval count estimate, the two exact digit moments, the uniform integral remainder and the quotient estimate. The uniform error covers every digit-interval endpoint and partial interval.
- **Open in this proof.** The optimal constant, the separate RH-free route via explicit unconditional prime-count estimates, and the paper's endpoint converse.

## ASSUMED-UNVERIFIED

Worldwide priority and canonical replay of the earlier reported \(C=2\) result remain unverified.
