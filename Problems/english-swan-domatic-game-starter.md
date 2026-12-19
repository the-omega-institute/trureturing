---
slug: english-swan-domatic-game-starter
bibkey: englishswan2026domatic
doi: 10.48550/arXiv.2603.13522
url: https://arxiv.org/abs/2603.13522v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic
---

# The effect of the starter on the domatic game number

## Problem

English and Swan state Conjecture 3.8 in §3.2, p. 12, “For all graphs $G$,
$|\operatorname{dom}_g(G,A)-\operatorname{dom}_g(G,B)|\le1$.”
The game numbers are defined here for nonempty finite simple undirected
graphs, including disconnected graphs and graphs with isolated vertices.
[Versioned conjecture](https://arxiv.org/pdf/2603.13522v1#page=12)

## Motivation

For a positive palette size, Alice and Bob start from an empty board and
take turns assigning any palette color to any uncolored vertex. The assignment
is permanent. Alice wins a full coloring if every closed neighborhood contains
every color. The number for each starter is the maximum palette size for which
Alice has a strategy against all legal Bob play.
The frozen Chuet development supplies the closed-neighborhood domatic
coloring predicate used to bound the palette of a winning full board.
[Game rules and definition](https://arxiv.org/pdf/2603.13522v1#page=1) · [Chuet development](../D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.lean)

## Gap

Theorem 3.7 gave each starter's maximum an upper bound of twice the other
maximum plus one. Its proof uses bounds on Bob's score in an auxiliary score
game. Theorem 3.2 compares palettes for a fixed starter.
[Theorem 3.2](https://arxiv.org/pdf/2603.13522v1#page=8) · [Theorem 3.7](https://arxiv.org/pdf/2603.13522v1#page=11)

## Route

Given an auxiliary Alice win with one extra color, use one auxiliary opening
in that color. Relabel the palette if Alice opened and choose any legal
extra-color opening if Bob opened. Begin the real game with the opposite
starter. The auxiliary game has exactly one fewer uncolored vertex. The
difference is a special vertex colored with the extra color in the auxiliary
game. Each retained auxiliary color class is contained in the corresponding
real class.

Play the same vertex on paired Alice moves and copy the auxiliary color
whenever it is retained. Copy a Bob move on an ordinary real vertex. If Bob
plays the special vertex while auxiliary play is active, assign the extra
color at a fresh auxiliary vertex and designate it special. When auxiliary
play finishes, its domination witnesses give every required witness in the real
game. The final assignment preserves them regardless of the player and color.

## Falsifier

A nonempty finite simple graph with the two starter-specific positive winning
maxima differing by at least two would refute the conjecture.

## Evidence

The Lean model uses the exact number of uncolored vertices for backward
induction. The existential Alice and universal Bob clauses range over legal
moves. A single color always wins. Each closed neighborhood in a winning full
coloring has at least as many vertices as colors, ensuring the existence of
each positive maximum. The exact statement is
`D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8`.
[Exact preregistration](https://github.com/the-omega-institute/trureturing/issues/45480) · [Frozen Lean proof](../D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.lean) · [Formal resolution](../Blueprint/D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.md)

## Triage

### What the settlement shows

**Proved** by `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.transfer` and
`D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8`.
The moving special vertex synchronizes the two starters while preserving all
retained-color witnesses. At any positive palette size $k$, a win with $k+1$
colors gives a win with $k$ colors and the opposite starter. Applying the
transfer in both directions strengthens Theorem 3.7 to an additive bound.

**Computed** by `python3 "$TRURETURING_LANE_DIR/checks/sharpness.py"`.
The maxima $(d_A,d_B)$ are $(1,2)$ on $K_2$ and $(2,1)$ on a $K_4$ with a leaf
attached. These examples attain both signs of the difference.
[Examples following Conjecture 3.8](https://arxiv.org/pdf/2603.13522v1#page=12)

**Open here.** The paper's Questions 5.1–5.3 concern degree-dependent bounds,
score growth and monotonicity, and changes after deleting a vertex or edge.
The starter bound supplies the desired starter comparison cited as motivation
for Question 5.2. The score variant counts dominating color classes across the
whole auxiliary palette and the transfer tracks only the retained classes.
The other questions remain independent proof obligations for this dossier.
An empty graph has vacuous coverage for every positive palette and hence no
finite maximum under the stated definition.
[Questions 5.1–5.3](https://arxiv.org/pdf/2603.13522v1#page=15)

## ASSUMED-UNVERIFIED

Priority beyond the reviewed literature remains unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/45480)
