---
slug: shankar-2026-question-9-4
bibkey: shankar2026canon
doi: 10.48550/arXiv.2608.30002
url: https://arxiv.org/abs/2608.30002v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ShankarWords/ActualWordExtremal.IsAdmissible
---

# Shankar's Question 9.4

## Problem

> Is there a finite-class generating tree, or a model by a fixed number of classical path or tree objects with local compatibility conditions, whose natural parameters recover (b, c, r) in Theorem 7.1?

[Question 9.4, §9.2, p. 25](https://arxiv.org/pdf/2608.30002v2#page=25) · [Planning issue #45684](https://github.com/the-omega-institute/trureturing/issues/45684)

## Motivation

Theorem 7.1 counts lattice words with equal multiplicity of the three letters
and no 321 subsequence. It splits at the final 1. Its parameters are the
numbers of twos and threes strictly before that 1 and the number of ones
strictly before the last of those twos. The Catalan term covers the case with
no earlier 2. [Theorem 7.1, pp. 18–19](https://arxiv.org/pdf/2608.30002v2#page=19)

## Gap

The published parameters are word-cut statistics. The question asks for
a classical model in which they are intrinsic path or tree statistics.

## Route

For each semilength $k$, use the $12$, $23$ and $13$ projections as Dyck
paths $A$, $B$ and $C$. The smaller letter steps east. Let $g_i$ count east
steps before north step $i$ of $A$ and let $h_i$ count north steps before
east step $i$ of $B$. At every paired index the local conditions are
$(g_i,h_i)\in V(C)$ and $g_i=k$ or $h_i=0$. The first lets the inverse
insert the $i$-th 2 at that vertex. The second rules out a 321 centered
there. Both coordinates are nondecreasing, and a vertex of $C$ lies at
a unique prefix length $g_i+h_i$. The insertion recovers each projection
and the full admissibility predicate.

The path reads $b$ from $A$ and $c$ from $C$ at their final east steps.
When $b>0$, $r=g_b$. When $b=0$, the optional $r$ is empty. In the latter
case $c=0$ and paths $A$ and $C$ consist of all their east steps followed
by all their north steps, with $B$ arbitrary, as in the paper's Catalan
case. The formal parameter theorem applies to every split at the last 1
and, within that prefix, every split at its last 2. Both maps preserve the three
readouts. They therefore restrict to mutually inverse maps at each specified
$(b,c,r)$, including empty fibers. With no final east step the readouts use
the empty prefix, so the empty word and empty triple lie in the
$(0,0,\mathrm{none})$ fiber at $k=0$.

## Falsifier

The proposed model would fail if an admissible word projected outside
the compatible triples, a compatible triple failed to reconstruct its
three projections, or either map changed a parameter. A discrepancy at
any literal cut would also falsify the parameter claim.

## Evidence

`tripleDyckEquiv` constructs the bijection. For every parameter triple,
`result` supplies a fiber equivalence whose two maps agree with projection
and insertion on the underlying objects. It also proves the literal
cut-parameter equalities. This gives the
fixed-path alternative of Question 9.4. A finite-class generating tree
and a Lean derivation of the ballot-binomial fiber counts are separate
questions. [Lean owner](../D5/S3/Combinatorics/ShankarWords/ShankarQuestion94.lean)

## Triage

Tier 1. The work and source comparison are tracked in the planning issue.
The related rectangular-poset sequence gives the unrefined totals.
[Literature note](../Library/Words/shankar2026canon.md)

## ASSUMED-UNVERIFIED

Priority across later literature remains unverified. OpenAlex records three
citing works. Scite identifies Scott Schubr's preprint on descent log-concavity,
and its OpenAlex record explicitly cites Shankar. Schubr's Section 2 gives a
cut-based summand and leaves the global three-projection equivalence outside
its scope. The OpenAlex citation list returned HTTP 429, and the accessible
OpenCitations and Semantic Scholar arXiv-ID lists were empty. Two of the three
OpenAlex identities remain unknown. [OpenAlex record](https://openalex.org/W7204872451) · [Schubr, version 3](https://doi.org/10.5281/zenodo.24793449) · [Literature disposition in #45684](https://github.com/the-omega-institute/trureturing/issues/45684)
