---
slug: sikora-2026-paint-threshold
bibkey: sikora2026alon
doi: null
url: https://arxiv.org/html/2611.37757v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/PaintLower.sikora_not_paintable
  - D5/S3/Combinatorics/Graph/Coloring/PaintUpper.sikora_paintable_upper
---

# The paint threshold of a balanced complete bipartite join

## Problem

> Determine the order of magnitude of the paint analogue
> $\min\{k:\chi_{P}(K_{m,m}\vee K_{k})=k+2\}$. By Theorem 1.1 it is at most
> $\lfloor(m-1)^{2}/2\rfloor$. Is it linear in $m$?

Write $T(m)$ for this least nonnegative clique size, with $m$ a positive
integer. The wording is the same in v1 and v2.
[Question 9.5, arXiv:2611.37757v1](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem5) ·
[Question 9.5, arXiv:2611.37757v2](https://arxiv.org/html/2611.37757v2#S9.Thmtheorem5)

## Motivation

The joined graph has two independent parts of size $m$ and $k$ singleton
parts. Every two vertices in different parts are adjacent. For positive $m$
all $k+2$ parts are occupied, so the chromatic number is $k+2$. The question
asks how many universal vertices make that same budget sufficient for online
painting.

## Gap

The source bound is quadratic in $m$. The two game strategies give
$\max(0,m-2)\le T(m)\le 42m$ for all $m\ge 1$, hence $T(m)=\Theta(m)$.
For $m\ge 4$ one can use the lower bound $m/2$.

## Route

A legal round marks a nonempty set of remaining vertices, deducts one token
from each, and paints any independent subset of the mark, possibly empty.
Painter loses if a vertex remaining after the reply has no tokens. An
empty remaining set wins, and a vertex painted with its last token is safe.
[Painting game with nonempty Lister moves](https://arxiv.org/html/1111.5458v2#Thmdefinitionx1) ·
[Token game and paint number](https://arxiv.org/html/2403.11888v4#S1.SS1)

The model uses a part-size vector `sikoraParts m k` and Mathlib's complete
multipartite graph. The paint number is the least winning uniform token
budget. Marking all remaining vertices on successive rounds forces at
least $k+2$ tokens. Thus success at budget $k+2$ is equivalent to equality
with the paint number.

For $k+3\le m$, Lister marks all remaining clique vertices and omits a
fresh vertex on each untouched side for each of the first $k+2$ rounds.
Already touched sides have all their surviving vertices marked. Each untouched
part has an always-marked vertex, so the mark is nonempty throughout these
rounds and survival forces one nonempty reply in each of the $k+2$ parts.
The omitted vertex in each side's unique chosen round survives with one token,
even if the reply paints only part of the mark. Marking both survivors wins
since they are adjacent.

At $k=42m$, Painter uses weights $2^r/2^t$, where $r$ is the remaining
clique size and $t$ the vertex's remaining token count. Write $W_A,W_B$
for the side totals. The first phase maintains
$16(W_A+W_B)+34m\le r$. The second maintains
$16(8mW_A+W_B)+2m\le r$. These estimates allow Painter to reply to a
clique-marked round with a clique vertex while waiting for a suitable
side reply. On rounds without clique marks, Painter takes the marked vertices
from the side with the greater weighted mark. On a clique-marked round, the
first phase switches by painting the marked vertices of side A when its
unmarked weight is at most $1/8$. The second phase uses the same test for
side B. Each switch can use an empty reply, with the clique token slack
decreasing from two to one to zero. After the switches the total side
weight is at most $5/8$, enough to finish by taking a marked clique vertex
when available and using the unscaled side rule otherwise. A successful
size therefore exists and the least such size satisfies the claimed bounds.

## Falsifier

A winning position for Painter from the initial budget $k+2$ when
$k+3\le m$, or a Lister win from the initial budget $42m+2$ on the join
with a clique of size $42m$, would contradict the corresponding strategy.

## Evidence

The declaration
`D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5`
asserts that for every positive natural $m$ there is a natural $k$ such that
the paint number at $k$ is $k+2$, every successful $j$ has $k\le j$, and
$k$ lies between the natural subtraction $m-2$ and $42m$.
[Issue #36518](https://github.com/the-omega-institute/trureturing/issues/36518)

### Small sizes

At $k=0$ the join is the original bipartite graph. For $m=1$, the graph
is $K_{k+2}$ and painting one marked vertex per round suffices with $k+2$
tokens, so $T(1)=0$. For $m=2$ the graph at $k=0$ is the four-cycle and
the source bound gives $T(2)=0$. For $m=3$ the verified lower strategy
rules out $k=0$, and the source bound gives $1\le T(3)\le 2$.
These deductions use the family result and the cited bound. When $m=0$
the two size-zero parts are empty and the graph is a $k$-clique with
paint number $k$, so the equality defining the threshold has no witness.
[Question 9.5 and its cited upper bound](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem5)

## Triage

The theorem establishes the order asked for in Question 9.5. The estimates
do not specify an optimal linear constant.

## ASSUMED-UNVERIFIED

Worldwide priority and other resolutions outside the cited sources remain
unverified.
