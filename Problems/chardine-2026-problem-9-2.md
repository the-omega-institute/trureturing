---
slug: chardine-2026-problem-9-2
bibkey: chardine2026highaltitude
doi: 10.48550/arXiv.2612.03291
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Games/ChardineThreeHalves.result
url: https://arxiv.org/abs/2612.03291v1
---

# Improving the factor two in Chardine's dial

## Problem

Clément Chardine, *Recamán’s sequence at high altitude*, arXiv:2612.03291v1,
Section 9, Problem 9.2 asks:

> Prove that W ≤ cD for some c < 2.

The answer is c = 3/2. For every finite sign word and any integer initial
height, let W count up-steps with an earlier witness in the sense of
Definition 3.1, and let D count down-steps. Then 2W ≤ 3D. The empty word is
included. [Resolved target](https://github.com/the-omega-institute/trureturing/issues/40442)

## Motivation

Problem 9.2 asks for a strict improvement to Proposition 7.2. At c = 3/2,
Theorem 7.1 gives the conditional substitutions ρ ≤ 1/5 and
limsup a(N)/N² ≤ 1/10. The same paper gives 1/14 for the latter by a separate
search. The stronger charge inequality W ≤ D remains open as Problem 9.1.

## Gap

The bound supplies an admissible constant. The best constant and the
stronger inequality in Problem 9.1 remain open.

## Route

A witnessed up-step from q either charges its last earlier descent
from q+1 or charges a descent from q−1 in its witness window. The two
charges give counts a and b at each descent height, whose descent
multiplicity is n. When n and b are both one at r, comparing source and
target areas shows that each of the a charges at r+2 requires three
descents from r+1 strictly before the sole descent from r. A descending
allocation processes all occupied heights using this local bound and
conserves all units through the last level.

## Falsifier

A finite sign word with 2W > 3D would contradict the bound. Its W count
must include all earlier sources satisfying Definition 3.1, with each
target contributing at most once.

## Evidence

The formal conclusion is
`D5.S3.Combinatorics.Games.ChardineThreeHalves.result`. The source note is
`Library/Analysis/chardine2026highaltitude.md`.

## Triage

Theorem. The universal bound settles the existence of a constant below two in
Problem 9.2. Its formal conclusion uses the original witness and exact counts.

## ASSUMED-UNVERIFIED

The optimal constant is undetermined by this proof.
