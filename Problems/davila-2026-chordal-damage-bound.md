---
slug: davila-2026-chordal-damage-bound
bibkey: davila2026zombiedamage
doi: 10.48550/arXiv.2607.16382
url: https://arxiv.org/abs/2607.16382
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Chordal/Characterization.isChordal
---

# Davila’s chordal damage conjecture

## Problem

Conjecture 21 asks whether every finite connected chordal graph satisfies
$dmg(G)=zdmg(G)\le\lfloor\gamma_c(G)/2\rfloor$.
The conjecture adds, “Moreover, this bound is sharp.”
Section 2 defines damage at the departure vertex when the robber completes
a move after a noncapturing pursuer turn. A pass also completes the turn.
An ordinary cop can pass or traverse an edge. A zombie at a distinct
vertex must traverse an edge that decreases its distance to the robber
by one. [Conjecture 21](https://arxiv.org/pdf/2607.16382v1#page=12) ·
[Definitions and Proposition 2](https://arxiv.org/pdf/2607.16382v1#page=4)

## Motivation

Davila’s results for trees and split graphs motivate extending equality
to chordal graphs. The repository’s perfect elimination order
characterization certifies the chordality of a finite witness.
[Source discussion](https://arxiv.org/pdf/2607.16382v1#page=12) ·
[Chordal characterization](../D5/S3/Combinatorics/Graph/Chordal/Characterization.lean)

## Gap

The central triangle supplies a connected dominating set of size three.
The attachments give the robber two safe departures against every
ordinary cop strategy.

## Route

Start with a triangle on $a,b,c$. For each cyclic edge $uv$, add three
vertices $x,y,z$ with edges $ux,vx,uy,xy,vz,xz$. The order that eliminates
the $y,z$ vertices first, then the $x$ vertices, then the triangle is a
perfect elimination order. The triangle is connected and dominating.
The three $y$ vertices have pairwise disjoint closed neighborhoods, so
every dominating set has size at least three.

For each cop start, the robber can choose an $x$ outside its closed
neighborhood. The cop cannot end the first move at $x$. The only vertex
in both closed neighborhoods $N[y]$ and $N[z]$ in that gadget is $x$,
so at least one of $y$ and $z$ is outside the cop's new closed
neighborhood. Moving there scores $x$. Passing after the second cop turn
scores the distinct second vertex. The strategy handles all legal
ordinary cop moves.

## Falsifier

An ordinary cop strategy keeping all plays at one damaged vertex or
fewer would invalidate the strategy certificate. An induced chordless
cycle or a dominating set of size two would invalidate a graph
certificate.

## Evidence

The twelve-vertex witness has connected domination number three. A single
robber strategy forces two distinct points against every ordinary cop
strategy, so its ordinary damage number is at least two. Equality
together with the proposed upper bound would force the ordinary damage
number to be at most one. [Lean source](../D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44846)

[Frozen record](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean.json)

## Triage

The safe exit followed by a pass forces two distinct departures while the
connected domination number is three. The safe exit obstructs the open-neighborhood
domination required by Huggan–Messinger–Porter’s Theorem 3.5 for ordinary damage one.
Lean proves the sufficient two-departure argument directly.
[Huggan–Messinger–Porter, Theorem 3.5](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p362.pdf#page=18)

The Lean result refutes the universal conjunction. Davila’s Proposition 2
gives $zdmg(G)\ge dmg(G)$, so the witness also violates the zombie upper
bound by itself. The characterization in Problem 25, including its
chordal equality question, and both exact damage values on the witness
remain undetermined by this argument.
[Proposition 2](https://arxiv.org/pdf/2607.16382v1#page=5) ·
[Problem 25](https://arxiv.org/pdf/2607.16382v1#page=14)

Theorem 5 still gives $zdmg(P_n)=dmg(P_n)=\lfloor n/2\rfloor-1$ for
$n\ge 2$. Since $\gamma_c(P_n)=n-2$ for $n\ge 3$, these paths still attain
the proposed bound.
[Theorem 5](https://arxiv.org/pdf/2607.16382v1#page=6) ·
[Path example](https://arxiv.org/pdf/2607.16382v1#page=13) ·
[Library note](../Library/GraphMetrics/davila2026zombiedamage.md)

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature screen remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44846)
