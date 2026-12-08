---
slug: anholcer-2026-problem-7-4-k4-menus
bibkey: anholcer2026fairdrafts
doi: null
url: https://arxiv.org/abs/2612.02800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation
---

# Anholcer et al. Problem 7.4, two-word menus for four agents

## Problem

Anholcer, Bartkowiak, Bosek and Grytczuk ask “Do two words suffice for K₄?”
in Problem 7.4 (Menus), printed page 14. The preceding bound fixes six
goods. [Paper, §§2.1 and 6.4 and Problem 7.4](https://arxiv.org/pdf/2612.02800v1#page=14)

A menu of size two fixes two six-turn words of agent labels before seeing
the profile. Each of the four agents independently assigns the six goods
the positive Borda scores 1 through 6 by a bijection and adds those scores
on bundles. Each turn takes the highest-scoring remaining good for the
called agent. For every profile, at least one of the two words must give
a bundle allocation that passes every ordered comparison of distinct
agents. In each comparison, the observer's own bundle must be worth
at least as much to her as the target bundle after deleting any one good.

| Source clause | Lean counterpart |
| --- | --- |
| Four agents, six goods and strict positive Borda scores | `Profile` gives each agent a permutation of the six goods. `score` assigns 6 to the first and 1 to the last. |
| Sincere complete draft and additive bundle values | `draft`, `bundle` and `value` |
| EFX on the complete comparison graph | `EFX` checks every ordered pair of distinct agents and every deletion. Deleting an observer's least-valued target good leaves the largest value, so this is equivalent to the paper's test. |
| Two words fixed before every profile | `claim` quantifies the two words and their lengths before the profile. The disjunction selects one whole word for all comparisons. |

## Motivation

The paper gives a three-word menu in Proposition 6.7 and asks whether
the menu can be shortened to two. The refutation was preregistered in
[#39114](https://github.com/the-omega-institute/trureturing/issues/39114).

## Gap

The endpoint `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result`
proves the literal negation of `claim`. The preregistration and independent
review located no earlier settlement in the sources they inspected.
Admission is `open-problem-resolution`.

## Route

A covering pair must contain a word that passes on the unanimous profile.
The exhaustive unanimous check puts every passing word, after renaming
agents, among `123344`, `123434` and `123443`. Each of the five certificate
profiles defeats all three words. For every possible second word, at
least one of those five profiles defeats it too. Sincere picking and
EFX are equivariant under renaming agents, so the selected profile
transfers to the original pair.

## Falsifier

A pair of six-turn words fixed in advance that covers every profile in
this model would contradict the endpoint. The enumeration permits repeated
words and words that omit agents.

## Evidence

The [Lean source](../D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.lean)
checks the unanimous screen, the simultaneous failures of the three
shapes, and the coverage of every second word. The
[Blueprint](../Blueprint/D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.md)
links the quoted question to the refutation. The five profiles were
found in the preregistered probe.

## Triage

### What the settlement shows

- Proved by `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result`.
  Every fixed pair fails together on a positive Borda profile. The
  unanimous screen restricts one word, and the five profiles force a
  common failure even after choosing the second word arbitrarily.
- Proved using that endpoint and Proposition 6.7. The minimum menu size
  is exactly three, `μ_K₄(6) = 3`. The paper's words `123443`, `124334`
  and `312442` supply the upper bound for precisely the same model.
  [Proposition 6.7](https://arxiv.org/pdf/2612.02800v1#page=14)
- Open here. The separate question about a universal word of length 13
  for the five-cycle and the general finiteness of menus for complete
  comparison graphs remain outside this settlement.

## ASSUMED-UNVERIFIED

Literature priority remains unverified beyond the bounded searches in
the preregistration and the independent review.
