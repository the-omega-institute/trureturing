---
slug: pain-modular-ackermann-conjecture-2-5
bibkey: pain2026modularackermann
doi: null
url: https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/PowerResidueRecursionFour
---

# Pain's universal threshold absorption conjecture

## Problem

For each natural number $k\ge 3$, set $N=2^k$ and $c=N-3$. For every depth $m\ge 3$, does there exist a natural threshold $\tau\le k$ such that $A_N(m,n)=c$ for every natural $n\ge\tau$? The recurrence is $A_N(0,n)=(n+1)\bmod N$, $A_N(m+1,0)=A_N(m,1)$, and $A_N(m+1,n+1)=A_N(m,A_N(m+1,n))$. [Definition 2.1](https://arxiv.org/html/2603.25677v2#S2.Thmtheorem1) · [Conjecture 2.5](https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5)

## Motivation

The frozen A374911 result illustrates how identities for power residues can control a recursion on naturals. In Pain's recurrence, the depth-three residue controls the beginning of the induction over depth.

## Gap

The source's depth-three formula supplies the threshold at depth three. The conjecture asks for a bounded threshold at every greater depth as well. [Issue #36524](https://github.com/the-omega-institute/trureturing/issues/36524)

## Route

Set $h=k-3$. At depth three the row grows strictly above its input for inputs below $h$ and equals $c$ from $h$ onward. For each row $f$ with those two properties, $f(x)\ge\min(x+1,c)$, so iterating from one gives a lower bound of $\min(t+1,c)$ after $t$ steps. Since the next row at $n$ is the $(n+1)$-st iterate, both properties carry forward. Each proposed threshold below $h$ fails already at depth three.

## Falsifier

For the claimed uniform threshold, any natural $k\ge 3$, $m\ge 3$ and $n\ge k-3$ with $A_{2^k}(m,n)\ne 2^k-3$ would refute it. For the least-threshold claim, a smaller natural threshold that works at every depth $m\ge 3$ would refute sharpness.

## Evidence

`D5/S3/Arith/Congruence/PainAckermann.pain_conjecture_2_5` proves the published quantifiers. In the same module, `least_threshold` characterizes precisely which natural thresholds work uniformly in depth.

## Triage

The source statement and the least uniform threshold are established for the recursion on all natural inputs. At $k=3$ the least threshold is zero.

## ASSUMED-UNVERIFIED

Worldwide priority remains unverified. The precise recursion, hypotheses and bounds in the 1993 predecessor by Froemke and Grossman have not been checked against the primary text.
