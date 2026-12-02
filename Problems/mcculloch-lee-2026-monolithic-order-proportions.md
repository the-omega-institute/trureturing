---
slug: mcculloch-lee-2026-monolithic-order-proportions
bibkey: mccullochlee2026manysameorder
doi: 10.48550/arXiv.2602.19340
url: https://arxiv.org/html/2602.19340v2#S6.Thmthm1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5
---

# McCulloch–Lee Question 6.1(5)

## Problem

For fixed positive \(k\) and fixed \(0<r<1\), can infinitely many
pairwise nonisomorphic finite nonsolvable monolithic groups have at
least a proportion \(r\) of elements of order dividing \(k\)? Does the
same hold for the proportion of elements of exact order \(k\)?
Monolithic means that there is a unique minimal nontrivial normal
subgroup. [Definition 2.1 and Question 6.1(5)](https://arxiv.org/html/2602.19340v2#S6.Thmthm1)

## Motivation

The question asks whether a fixed-order population can stay large
in a nonsolvable family whose nontrivial normal subgroups share a
unique minimum.

## Gap

Question 6.1(5) is posed for nonsolvable monolithic groups. The paper
also discusses a soluble quotient by the monolith. The same witnesses
cover that stronger restriction because their quotients are abelian.

## Route

Take the regular wreath products \(G_n=A_5\wr (C_2)^n\) for \(n\ge4\).
The base has trivial centralizer. A nonidentity element of the base
in a normal subgroup yields a nontrivial commutator in a single
coordinate. Simplicity gives the full coordinate factor, and
translations give every coordinate factor.

For a nonidentity translation, partition the coordinates into pairs.
Squaring a wreath-product element multiplies its two values along
each pair in the two possible orders, giving conjugate products.
Each tuple of pair products has the same number of preimages.
If the tuple contains values of orders two, three and five, the square
has order thirty and the original element has order sixty. A union
bound shows that more than five eighths of the tuples contain all three
orders for \(2^{n-1}\ge8\). At least fifteen sixteenths of the group
lies above a nonidentity translation. The product of these bounds is
greater than one half. Every square lies in the base, whose exponent
divides thirty.

## Falsifier

A witness at rank \(n\ge4\) fails if it has a nontrivial normal subgroup
missing the base, is solvable, is isomorphic to a witness of another
rank, has an element whose order does not divide sixty, or has at most
half its elements of exact order sixty.

## Evidence

The Lean theorem uses the regular wreath product in Mathlib, with
the base specified by the projection kernel. Its strict cardinality
inequality is stated as a ratio of natural cardinalities in the
rationals. The bound on all element orders yields proportion one for
the dividing-order question.

## Triage

### What the settlement shows

The same family answers both parts with \(k=60\) and \(r=1/2\). The
cardinalities \(60^{2^n}2^n\) increase strictly, and the quotient
by the monolith is abelian. The family also shows that requiring this
quotient to be solvable preserves both affirmative answers.
[Formal theorem](../Blueprint/D5/S3/FiniteGroups/WreathProducts/McCullochLee.md)

## ASSUMED-UNVERIFIED

The source reading is anchored to arXiv version 2. Global literature
priority for this exact family and best possible constants remain
unverified.
