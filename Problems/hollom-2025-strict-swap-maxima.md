---
slug: hollom-2025-strict-swap-maxima
bibkey: hollom2025balanced
doi: 10.37236/13491
url: https://arxiv.org/abs/2410.07993v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap_perfect
---

# Hollom's strict swap maxima

## Problem

Hollom asks for the largest strict local score as a function of the number
of colours and for the gap from the minimum in the same colouring. The
complete graph has $2kn$ vertices for positive integers $k,n$. Its score
is the sum of the absolute deviations of the matching colour counts from
$n$. Strictness requires every swap on two distinct matching edges to
increase the score, for both alternate pairings.
[Preprint Question 4.1](https://arxiv.org/html/2410.07993v1#S4.Thmtheorem1) ·
[Journal Question 12](https://doi.org/10.37236/13491) ·
[Preregistration #39857](https://github.com/the-omega-institute/trureturing/issues/39857)

## Motivation

Both alternate pairings preserve perfectness. The question allows arbitrary
host colourings in its wording. In the surrounding balanced setting each
colour occurs on $n(2kn-1)$ host edges. The two readings give different
extrema at three colours.

## Gap

The global estimates for balanced hosts bound the score of some perfect
matching. The local question quantifies over every strict local minimum and
asks whether the upper bound is attained for each palette size. The
literature checked in #39857 did not contain that exact settlement.

## Route

The score is even because the deviations sum to zero. At score at least
four, two sequential surplus deletions lower it by two and either pair of
insertions costs at most two. At score two, strictness restricts where
deficit-coloured edges can occur. In the balanced three-colour case, counting
their incidences contradicts the prescribed host count. Explicit small
witnesses and a balanced extension by one fresh colour and matched edge
give attainment.

## Falsifier

A perfect matching satisfying the strict inequalities for both alternate
pairings and exceeding the claimed maximum for its palette and host
assumption would falsify the corresponding upper bound. The comparison
matching for a gap must use the same host colouring and target.

## Evidence

The settling declaration is
`D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.result`.
The upper bounds apply to every positive target $n$. Each attainment
statement chooses a positive $n$ after fixing the positive palette size
$k$. At $k=n=1$ there is a single matched edge and strictness is vacuous.

## Triage

### What the settlement shows

Proved by `Question.result`. The unrestricted maximum is zero for
$k\le2$ and two for $k\ge3$. The balanced maximum is zero for $k\le3$
and two for $k\ge4$. The global minimum in the same colouring is attained
and differs from a strict local minimum by at most two. For every $k\ge5$
a balanced host at $n=1$ attains that gap with scores two and zero.

The result quantifies over strict local minima and concerns the local
question in the paper. The global existence theorem and weakly
swap-minimal matchings have their own hypotheses.

## ASSUMED-UNVERIFIED

Worldwide priority beyond the sources recorded in #39857 remains unverified.
The sharp balanced gap claim has range $k\ge5$.
