---
slug: eliahou-et-al-buchweitz-unimodality
bibkey: eliahou2023buchweitz
doi: 10.1007/s00574-022-00322-8
url: https://arxiv.org/abs/2011.09187v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem15
  - D5/S3/Arith/Additive/NumericalSemigroupRealizability
---

# Unimodality of the Buchweitz excess

## Problem

Question 4.2 asks whether $\beta_A(n)=|nA|-(2n-1)(|A|-1)$ is unimodal for
every finite $A\subseteq\mathbb Z$, in particular for numerical semigroup
gapsets. Here $nA$ uses exactly $n$ summands with repetitions, and
Definition 1.1 takes $n\ge1$. Unimodality means weak increase through a
mode followed by weak decrease. The refutation also works with indices
restricted to $n\ge2$.
[Question 4.2](https://arxiv.org/pdf/2011.09187v2#page=12)

## Motivation

Every upper level set of a unimodal sequence is an interval. In
particular, unimodality would imply the interval property for the
positive support on $n\ge2$ asked for in Question 4.1. The frozen
motivation modules concern iterated sumsets and numerical semigroups.
[Question 4.1 dossier](eliahou-et-al-buchweitz-interval.md)

## Gap

A strict valley can occur even when the positive support is an interval.
Taking $k=1$ in the source's Proposition 3.7 gives $\beta_G(2)=-2$,
$\beta_G(3)=-4$ and $\beta_G(9)=2$, with $\mathcal B(G)=[9,11]$. The
multiplicity-$87$ example additionally places a nonpositive value
between two positive values.
[Proposition 3.7](https://arxiv.org/pdf/2011.09187v2#page=8) ·
[Signed excess formulas](https://arxiv.org/pdf/2011.09187v2#page=11)

## Route

Use $G=[1,86]\cup\{102,104,106,162,163,172,173\}$. The interval dossier
proves that $G$ is a gapset and derives its signed counts for all $n\ge1$
from the exact sumset recurrence.
[Recurrence and full table](eliahou-et-al-buchweitz-interval.md#route)

## Falsifier

The indices $2<3<6$ have $\beta_G(2)=3$, $\beta_G(3)=0$ and
$\beta_G(6)=3$. If a mode is at least $3$, weak increase gives
$\beta_G(2)\le\beta_G(3)$. If a mode is at most $3$, weak decrease gives
$\beta_G(3)\ge\beta_G(6)$. Both contradict the triple. This refutes
unimodality for gapsets and hence for finite integer sets.

## Evidence

The first registered event concerns a valley with positive outer values
and a nonpositive middle value within $2\le m,n\le12$. Its exhaustive
negative result is confined to that event. The displayed strict valley
uses $m=87$ and is established by the independent witness computation.
[Bounded enumeration](eliahou-et-al-buchweitz-interval.md#evidence) ·
[Registered event](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7296967594)

## Triage

A strict valley at three specified indices refutes the full unimodality
assertion. Its endpoint signs also give the disconnected support required
to refute the interval assertion.

## ASSUMED-UNVERIFIED

Literature priority and the least possible multiplicity of a strict
valley are unclaimed. The literature note records the related 2024
sumset result and the separate quantifiers of Question 4.3.
[Literature note](../Library/Semigroups/eliahou2023buchweitz.md)
