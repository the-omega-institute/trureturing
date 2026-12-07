---
slug: desai-q17-4-near-full-oscillation
bibkey: desai2026separation
doi: null
url: https://arxiv.org/html/2612.04448v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit
  - D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit
---

# The near-full two-cycle oscillation in Desai's Question 17.4

## Problem

“Does $\operatorname{Osc}_k(n)$ obey the same threshold as $\kappa(1)$?”
The interpretation registered in [#40604](https://github.com/the-omega-institute/trureturing/issues/40604)
uses the near-full range of Remark 1.11 and the scale of the full-cycle
endpoint. For every integer sequence with eventually $2\le k(n)\le n$
and $n\le2k(n)$, set $c(n)=n\mathbin{\dot-}k(n)$ and
$T(n,k)=n(n-1)\operatorname{Osc}_k(n)$. If $c(n)^2/n\to\lambda\ge0$,
then $(-1)^n T(n,k(n))\to e^{-2\lambda}$. If $c(n)^2/n\to+\infty$,
then $T(n,k(n))\to0$.
[Question 17.4](https://arxiv.org/html/2612.04448v1#S17.Thmtheorem4) · [Remark 1.11](https://arxiv.org/html/2612.04448v1#S1.Thmtheorem11)

## Motivation

Proposition 17.2 writes the oscillation as the signed overlap expectation
with a rational weight and a cutoff at overlap two. The exact full-cycle
value is $T(n,n)=(-1)^n n/(n+2)$, which fixes the scale for comparison
with the parity kernel.
[Proposition 17.2](https://arxiv.org/html/2612.04448v1#S17.Thmtheorem2)

## Gap

A critical-window limit for the unweighted kernel is available in
Theorem 1.10. The bounded literature screen in the preregistration found
no confirmation of the weighted limits among the checked works. The
printed question leaves its quantifier range implicit.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/40604)

## Route

A uniform estimate replaces the random weight by the weight at
$\lfloor k^2/n\rfloor$. The overlap variance and an exponential
lower-tail estimate control the error. In the critical window the
reference weight tends to one and the binomial-moment expansion of the
complementary overlap gives the profile. Above that window a
first-split-pair swap cancels the parity sum except on samples with no
split. The split-count variance bounds their mass.

## Falsifier

An error in the cutoff or coefficient, or a sequence in the stated
range that has a different scaled limit, defeats the scoped claim.

## Evidence

The typed `Proved` claim for this scoped dossier has two members
`D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit`
and
`D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit`.

The compiled critical theorem assumes eventual $k(n)\le n$ and a finite
real limit of $c(n)^2/n$. Nonnegativity of the scale gives $\lambda\ge0$.
The finite limit also gives $c(n)/n\to0$, so eventually $2\le k(n)$
and $n\le2k(n)$. The compiled supercritical theorem assumes eventual
$n\le2k(n)$ and $c(n)^2/n\to+\infty$. The growing scale gives eventual
$k(n)<n$, and the midpoint bound gives eventual $2\le k(n)$. Thus both
theorems imply the registered statements, with $n=2k(n)$ still allowed
in the decay regime.

## Triage

### What the settlement shows

Within the registered near-full range the weighted correction has critical
profile $e^{-2\lambda}$ after removing the full-cycle sign, and it
vanishes above the window, including at the midpoint. The two limits
follow from concentration of the overlap weight and parity cancellation.

The broader deficit-based decay assertion on $2\le k\le n$ fails along
a separate compiled subsequence $n=j^3$, $k=j$. There,
$(n-k)^2/n\to+\infty$, $T(n,k)\to5/24$, and $\kappa(1)\to1$.
The subsequence lies outside the registered range for every $j\ge2$.
The implication from $\kappa(1)\to0$ to $T(n,k)\to0$ on the wider range
is a distinct question. A sparse sequence with vanishing kernel and
diverging scaled correction has a written derivation.

## ASSUMED-UNVERIFIED

The broader historical-priority claim is outside the literature screen.
The further sparse sequence has no compiled result in this delivery.
