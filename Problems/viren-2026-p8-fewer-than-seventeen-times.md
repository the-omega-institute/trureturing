---
slug: viren-2026-p8-fewer-than-seventeen-times
bibkey: viren2026uniformaveragemixing
doi: 10.48550/arXiv.2612.12347
url: https://arxiv.org/html/2612.12347v1#S7.p3.1
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/CausalMoments/FiniteMomentSupportReduction.exists_momentCompression
---

# Fewer than seventeen times for uniform average mixing on the eight-vertex path

## Problem

Shourya Viren asks in Section 7, “Second, what is the minimum support size,
and do fewer than 17 times suffice for q=9?” Here $q=9$ is the path $P_8$.
The sufficiency question asks for a finite probability law on actual walk times
whose average mixing matrix is $J/8$. [Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## Motivation

Theorem 1.1 and Appendix A supply a positive law with seventeen distinct positive
times. A support reduction must preserve the same law across all 64 matrix entries.
The minimum support size is a separate question. [Viren, Theorem 1.1](https://arxiv.org/html/2612.12347v1#S1.Thmtheorem1) · [Appendix A](https://arxiv.org/html/2612.12347v1#A1)

For comparison, `exists_momentCompression` preserves the retained features of a
finite rational law with at most one more profile than feature coordinates.
The walk averages real features along a continuous curve of physical times,
which allows a further support reduction.

## Gap

The versioned source states the fewer-than-seventeen question explicitly.
The bounded source and repository check is recorded in the planning issue.
[Issue #42506](https://github.com/the-omega-institute/trureturing/issues/42506)

## Route

1. Conjugating by alternating unit complex phases gives a real skew-symmetric
   path generator. Transposition and reversal reduce the off-diagonal entries to
   sixteen representatives. Each row sum determines its diagonal entry.
2. Append a normalization row to the coordinate matrix at the seventeen
   Appendix A times. Fixed-point arithmetic and analytic exponential bounds
   certify an invertible exact matrix and a strictly positive exact solution.
3. Move the first column along the physical curve toward the second column.
   The intermediate value theorem gives a point at which one replacement weight
   vanishes, all remaining weights are nonnegative, and all target coordinates
   are preserved. Filter by positive weight and sum over fibers of the time map.

## Falsifier

The result requires a nonempty finite set $S$ of real times with $\lvert S\rvert \le 16$,
and a real weight function $w$ with $t>0$ and $w(t)>0$ for every $t \in S$.
It requires $\sum_{t \in S} w(t)=1$ and
$\sum_{t \in S} w(t)\lvert \exp(itA)_{uv}\rvert^2=1/8$ for every pair $u,v$ of the eight
vertices. Here $A_{uv}$ is one exactly for consecutive vertices and zero
otherwise. The time set is the image of positive-weight indices, and its
weight at each time is the sum over that fiber.

## Evidence

`D5/S3/Quantum/Walks/VirenP8/Support.result` proves the finite-support
statement. The exact starting system uses the seventeen Appendix A
numerators with denominator 100. Invertibility follows from the bound
on the preconditioned residual, and the exact solution is within 1/250
of the approximate weight vector in supremum norm. [Appendix A, Table 6](https://arxiv.org/html/2612.12347v1#A1.T6)

## Triage

The sufficiency question is a named external open question from Section 7.
The bound leaves the minimum support size open.
[Issue #42506](https://github.com/the-omega-institute/trureturing/issues/42506)

## ASSUMED-UNVERIFIED

The bounded literature check leaves priority outside the searched scope
unverified. The exact minimum support size is outside this result.

The escape audit's source selector and helper registration evidence are
unfinished. [Issue #42562](https://github.com/the-omega-institute/trureturing/issues/42562)
