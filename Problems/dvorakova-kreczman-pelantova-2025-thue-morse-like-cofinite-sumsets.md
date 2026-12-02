---
slug: dvorakova-kreczman-pelantova-2025-thue-morse-like-cofinite-sumsets
bibkey: dvorakovakreczmanpelantova2025thuemorselike
doi: null
url: https://arxiv.org/pdf/2506.04407v1
triage: theorem
motivation_gids:
  - D5/S1/Words/SubstitutionPrefixEnvelope
---

# Cofinite same-colour sumsets of Thue-Morse-like words

## Problem

For each integer k ≥ 2, let x(k,i) be the bit at position i in the
projection of the fixed point of the morphism in equations (1.1) and (1.2)
of Dvořáková, Kreczman and Pelantová, arXiv:2506.04407v1. Positions start at
zero. For each colour c, determine whether every sufficiently large
natural number is a sum of two positions of colour c. The final bullet of
Section 7 motivates the cofinite question. [Exact source](https://arxiv.org/pdf/2506.04407v1)

## Motivation

Shallit gives the individual thresholds 10 and 2 for the zero and one
classes respectively at k=3. The cofinite question asks for a threshold
at every delay. [Theorem 43](https://arxiv.org/html/2503.01026v3)

## Gap

A uniform decomposition has to handle both colours at each k, including
k=2. It must use the projected fixed point of the paper's morphism.

## Route

The j-th iterate from the unprimed zero has length U(k,j). Its projection
appends a complemented prefix at each delayed recurrence step. Within
a greedy weight interval, this flips the colour after translating an
index by the leading weight. A simultaneous induction constructs mixed
and same-colour decompositions. Separate weight splits handle the zero,
exceptional and singleton-weight remainders when constructing the two
positive same-colour summands.

## Falsifier

A k ≥ 2, a colour c, and an n ≥ U(k,3k) with no positive pair of
positions of colour c summing to n would refute the stated bound.

## Evidence

The Lean endpoint `cofinite_sumsets` in
`D5/S1/Words/ThueMorseLikeCofiniteSumsets.lean` gives natural numbers a,b
with a+b=n, x(k,a)=x(k,b)=c, a>0 and b>0. The threshold is the length
of the 3k-th iterate from the unprimed zero. The theorem permits equal
summands.

## Triage

Theorem. At every k ≥ 2 the same threshold U(k,3k) works for both colours.
Minimal thresholds and priority in the later literature are undetermined.

## ASSUMED-UNVERIFIED

Later-literature coverage is incomplete.
