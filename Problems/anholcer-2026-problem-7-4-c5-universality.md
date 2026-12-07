---
slug: anholcer-2026-problem-7-4-c5-universality
bibkey: anholcer2026fairdrafts
doi: null
url: https://arxiv.org/abs/2612.02800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation
---

# Anholcer et al. Problem 7.4, thirteen turns on the five-cycle

## Problem

Problem 7.4 (Menus) asks “Is 13 ∈ σ(C₅)?” as its second question.
Its positive assertion fixes a word of thirteen agents’ labels and then
quantifies over all positive Borda profiles on five agents and thirteen
goods. Each agent may choose any bijection from the goods to the scores
1 through 13 and adds those scores on bundles. The called agent takes her
highest-scoring remaining good. In each of the two directions of a cycle
edge, the observer must value her own bundle at least as much as the
target's bundle after deleting any one of its goods.
[Problem 7.4 and §2.1](https://arxiv.org/pdf/2612.02800v1#page=14)

## Motivation

Theorem 6.8 gives five rotations of a single word that cover all profiles
when the choice of rotation can depend on the profile. The existence of a
word fixed across profiles is the additional assertion. The exact
question is preregistered in [#39761](https://github.com/the-omega-institute/trureturing/issues/39761).

## Gap

The endpoint `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result`
proves the literal negation of the closed `claim`. Admission is
`open-problem-resolution`.

## Route

Give goods turn labels. Use the companion's top-block rankings to force
bundle sizes 2, 2, 3, 3, 3. When a three-pick target has taken twice
before the observer's second turn, promote those two target goods and the
observer's first good to the first three ranking slots. Delete the target's
third good so that both promoted goods remain. Their combined score
exceeds the score of the observer's first good by at least
\(12+11-13=10\). For EFX, the observer's later picks must make up that
difference. This puts both second turns of an adjacent three-pick pair
within the first eight turns, and puts both picks of each
neighboring two-pick agent there as well. The two placements of the
smaller bundles up to cycle symmetry either require ten early picks or
leave one three-pick agent with three late goods. A neighboring good
can then be retained at score 13 against an own total of at most
\(5+4+3=12\). [Companion Lemma 6.1 and Corollary 6.2](https://arxiv.org/html/2611.41596v1#S6.Thmtheorem1)

## Falsifier

A fixed thirteen-turn word that gives EFX for every independent
positive Borda profile on the five-cycle would contradict the endpoint.
The claim permits every word of that length, including words that omit
an agent.

## Evidence

The [Lean source](../D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.lean)
uses a permutation from turn indices to goods for the unique sincere
draft, the standard five-cycle, and the comparison after every deletion.
The [Blueprint](../Blueprint/D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.md)
connects the refutation to the published question.

## Triage

### What the settlement shows

- Proved by `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result`.
  Every fixed thirteen-turn word fails along some directed cycle edge for a
  positive Borda profile.
- The endpoint and Theorem 6.8 give \(2\le\mu_{C_5}(13)\le5\). The published
  base word has worst defect 1. The refutation and the integrality of
  Borda values therefore give optimal worst defect 1 for a single word.
  [Theorem 6.8](https://arxiv.org/html/2612.02800v1#S6.Thmtheorem8)
- The exact minimum menu size within two through five remains open here.

## ASSUMED-UNVERIFIED

Literature priority is unverified beyond the searches in the
preregistration and the independent mathematical check.
