---
bibkey: israeligoldenfeld2006coarsegraining
authors: Navot Israeli; Nigel Goldenfeld
year: 2006
title: "Coarse-graining of cellular automata, emergence, and the predictability of complex systems"
doi: 10.1103/PhysRevE.73.026203
url: https://arxiv.org/abs/nlin/0508033v1
claim: "Equation (1) is the commutativity condition under which a projection of blocks of cells carries several steps of one cellular automaton to one step of another."
strata_touched:
  - D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets
license: citation-only
triage: anchor
---

# Projections of blocks of cells that commute with the dynamics

## Verified locator

[Journal DOI](https://doi.org/10.1103/PhysRevE.73.026203), Physical Review E 73 (2006), 026203.
[Version 1](https://arxiv.org/abs/nlin/0508033v1), Section III, equations (1) and (2).

## Statement used

A cellular automaton A is coarse-grained to a cellular automaton B by a projection P of blocks of N
cells to single cells when P applied after T steps of A equals one step of B applied after P, for
every initial configuration. The authors search the elementary rules for such pairs.

## Relation to the Lean results

`ScaleSets.ScaleLaw` asks for the opposite direction. It inflates each cell to a constant block and
requires that b steps of a rule on the inflated configuration equal the inflation of one step of the
same rule. The paper is cited for the related notion only. It contains no classification of the
rules that satisfy the inflation law.
