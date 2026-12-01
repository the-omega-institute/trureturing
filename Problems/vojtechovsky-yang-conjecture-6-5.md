---
slug: vojtechovsky-yang-conjecture-6-5
bibkey: vojtechovskyyang2019racks
doi: 10.1090/mcom/3409
url: https://arxiv.org/abs/1911.04991v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result
---

# Vojtěchovský–Yang Conjecture 6.5

## Problem

> Let $p$ be a prime. Then $r_{\mathrm{med}}(p)-r_{\mathrm{2-red}}(p)=p-2$ and $q_{\mathrm{med}}(p)-q_{\mathrm{2-red}}(p)=p-2$.
> In particular, every medial rack of order $p$ that is not 2-reductive is a quandle.

The four quantities count isomorphism classes. The carrier has (p)
elements, every left translation is bijective, and the operation is left
self-distributive. The medial and 2-reductive laws are the four-variable
identities in §1.1. [Preprint, Conjecture 6.5, p. 15](https://arxiv.org/pdf/1911.04991v1#page=15)

## Motivation

The two differences isolate the classes for which 2-reductivity fails.
Classifying those racks also determines whether each class consists of
quandles.

## Gap

The connected classifications start from transitivity of the left
multiplication group. A prime-order medial rack comes with no transitivity
assumption. The missing implication is that failure of 2-reductivity forces
transitivity of the displacement group.

## Route

For a chosen left translation, the index of its centralizer in the abelian
displacement group divides each displacement-orbit size. It divides the
prime order of the carrier. Index one yields 2-reductivity. Index (p)
gives a single orbit and a regular action. In cyclic coordinates the
left translation at zero is multiplication by (a), and conjugating by
translations recovers (x*y=(1-a)x+ay). The nonzero multipliers different
from one give distinct isomorphism classes, all idempotent.

Etingof, Guralnick and Soloviev classify connected prime racks in Lemma 3.
Hulpke, Stanovský and Vojtěchovský count connected affine quandles in Theorem
7.3 and Example 7.5. Bonatto's Corollary 4.10 treats connected medial racks.
[Connected racks](https://arxiv.org/pdf/math/0007170v1) · [Connected quandles](https://arxiv.org/pdf/1409.2249v2) · [Connected medial racks](https://arxiv.org/pdf/2004.05370v1)

For quandles, the affine meshes of Jedlička, Pilitowska, Stanovský and
Zamojska-Dzienio also give the result with an orbit argument. For a fixed
target orbit, the inter-orbit maps have the same image for every source
orbit because their displacement commutators use the same conjugation.
Its order divides every orbit size and is one in the disconnected
prime-size case. Theorem 6.9 then gives 2-reductivity.
[The structure of medial quandles](https://arxiv.org/pdf/1409.8396v2)

## Evidence

The declaration `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result`
gives both differences and idempotence on an arbitrary prime-cardinality
rack carrier. The counts use actual operation tables on `Fin p` modulo
operation-preserving bijections. Idempotence is the additional law for the
quandle counts. [Preregistered statement and literature scope](https://github.com/the-omega-institute/trureturing/issues/37536) · [Library locator](../Library/FiniteGroups/vojtechovskyyang2019racks.md)

## Falsifier

A prime-size medial rack with more than one displacement orbit and a
nontrivial centralizer index would contradict the index argument. An
isomorphism between affine operations with distinct eligible multipliers
would contradict the uniqueness needed for the count.

## Triage

### What the settlement shows

The displacement-orbit index and multiplier classification give the
two exact (p-2) differences in
`D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result`. The parameter
space is empty at (p=2), where the medial and 2-reductive classes
agree in both families. The source's composite-order and asymptotic
questions are outside the prime-size conclusion.

## ASSUMED-UNVERIFIED

The literature scope is the bounded search in the preregistration. Publication
priority is unverified. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/37536)
