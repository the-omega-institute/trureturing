---
slug: munoz-nuno-2026-p1-recurrence
bibkey: munoznuno2026exactstructure
doi: 10.48550/arXiv.2611.39857
url: https://arxiv.org/abs/2611.39857v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence
---

# Recurrence classes on the p = 1 edge

## Problem

Muñoz and Nuño ask in §9(ii) for “a proof of the recurrence structure on the edge $p = 1$ for every $L$.” In their binary ring model, $L \ge 3$ and $0<r<1$. If $4\mid L$, the four rotations of repeated $0011$ are absorbing and are precisely the recurrent states. If $4\nmid L$, the full configuration space is one recurrent communicating class. [Versioned question](https://arxiv.org/pdf/2611.39857v1) · [Exact target #38465](https://github.com/the-omega-institute/trureturing/issues/38465)

## Motivation

The closed classes distinguish the irreducible case from the case with four absorbing states.

## Gap

Proposition 9 classifies the absorbing states and shows that either consensus reaches every configuration in one step. Appendix A.2 checks recurrence for $3\le L\le22$. The general classification requires a path from each nonfrozen configuration to consensus.

## Route

Form walls $w_i=x_i\oplus x_{i+1}$ and stagger them by $z_i=w_i\oplus(i\bmod 2)$. Interior flips transpose unequal adjacent staggered bits. In odd length, a flip at the wraparound site can change weight by two. In even length, two adjacent eligible flips in the same synchronous step realize $010\to111$ and $101\to000$. Wall parity makes the target weight $\lfloor L/2\rfloor$ accessible in increments of two. The feasible even-length extremes are frozen. At the target weight, rearranging to the parity word makes all walls zero.

## Falsifier

A nonfrozen state with no positive path to either consensus, an additional closed class when $4\mid L$, or a pair with no positive path when $4\nmid L$ would contradict the classification.

## Evidence

The theorem MunozNuno.all_ring_classification proves the support equivalence for the synchronous product matrix and classifies its closed communicating classes. It includes paths from every nonfrozen state to either prescribed consensus and all-pairs reachability in the irreducible case.

## Triage

Theorem for finite rings of arbitrary length $L\ge3$ on the edge $p=1$ with $0<r<1$.

## ASSUMED-UNVERIFIED

Exhaustive later literature and historical priority remain unverified.
