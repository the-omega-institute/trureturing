---
slug: song-2026-cayley-problem-10-3
bibkey: song2026cayley
doi: 10.48550/arXiv.2612.04388
url: https://arxiv.org/abs/2612.04388v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result
---

# Song’s Problem 10.3

## Problem

“Determine $\operatorname{Prim}(1212)$ and deduce $\operatorname{Cay}(1212)$ via (25).” Here a ranked word has exact alphabet $[k]$, and an occurrence is a scattered quadruple $i<j<r<s$ with $w_i=w_r<w_j=w_s$. Primitive words have positive length and unequal adjacent letters. The preceding discussion of Problem 10.2 allows a decomposition that records unbounded data. The all-degree structural reading of Problem 10.3 uses that allowance. [Song, arXiv v1, Problem 10.3](https://arxiv.org/html/2612.04388v1#S10.Thmtheorem3) · [Preregistration #40513](https://github.com/the-omega-institute/trureturing/issues/40513#issuecomment-7445400570)

## Motivation

A deletion of all copies of the minimum reduces the alphabet and keeps the original order of the remaining positions. The crossing thresholds of this reduced word distinguish legal insertion gaps and supply the state needed to continue the recursion.

## Gap

The fixed-alphabet automata of Brändén and Mansour, support inversion and the general run transform already give the coefficients. The structural question asks for the primitive class and the corresponding reconstruction of all avoiders. The all-length natural inverses and the threshold-only recurrence answer that formulation. The preregistered literature screen for those constructions is bounded. [Brändén and Mansour, §2](https://arxiv.org/pdf/math/0309269v1) · [Cerbai, Claesson, Ernst and Golab, Proposition 7.3 and Lemma 8.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p267.pdf)

## Route

For a shorter word $u$ of length $p$, write
$D_u(b)=\max(\{i\le b:\exists j>b,\ u_i=u_j\}\cup\{0\})$ at gaps $0\le b\le p$.
The empty word supplies the unique seed. For a smaller nonempty avoider, all old ranks increase by one before insertion. Exactly one of two moves reconstructs the original primitive word.

- Mark the first occupied gap $a$. Choose any further gaps $b>a$ with $D_u(b)\le a$, and place one new minimum at each selected gap, including $a$.
- Mark a position $t$. Duplicate its letter and insert the first new minimum between the copies. Choose any old gaps $b\ge t$ with $D_u(b)<t$ and place one new minimum at each. The cut $b=t$ is immediately after the right copy.

The weak bound follows by testing whether two copies of an old rank could cross a later occupied gap with their left occurrence after the first occupied gap. An adjacent equal pair in the reduced word forces the cut to have threshold equal to the cut. This can occur only at the first occupied gap. Removing the right copy yields the split inverse. Duplicating position $t$ in the forward direction shifts any crossing threshold at least $t$, which gives the strict test.

## Falsifier

A legal move producing an occurrence or a flat, an avoider with two inverse moves, or two words with identical profiles yielding different eligibility or profile updates under the same move would defeat the corresponding claim. Both endpoint gaps and the degree-zero seed are included.

## Evidence

The natural bijections act on every finite chain and commute with increasing bijections. For a split, duplication leaves earlier cuts unchanged, sets the internal cut to $t$, and shifts the threshold at a later cut by one exactly when the old threshold is at least $t$. For minimum insertion, each new cut takes the maximum of the relocated old threshold and the last inserted minimum to its left when another inserted minimum lies to its right. The zero threshold stays zero under relocation. The move determines the pullback cut and relocation. The recurrence adds each source profile’s weight once per legal move to its destination. This gives the cardinality of each profile fiber, first at fixed exact rank and then summed over all ranks. The primitive count excludes the degree-zero seed. [Lean development](../D5/S3/Combinatorics/Permutation/Cayley/Song1212.lean) · [Recurrence](../D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.lean)

For the derivative species, the ordinary run starts lie in the original derivative chain with its induced order. Adjoin the distinguished first position to recover the primitive derivative. Every complementary label inherits the letter of the preceding start, giving the unique set structure on the complement. This gives the natural bijection in Song’s equation (25). The general run transform is due to Cerbai, Claesson, Ernst and Golab. The coefficient consequence over $\mathbb Q$ is $C'(x)=e^xP'(x)$ and $C(x)=1+\int_0^x e^tP'(t)\,dt$, with $P(0)=0$ and $C(0)=1$. [Equation (25)](https://arxiv.org/html/2612.04388v1#S10.E25) · [Run transform](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p267.pdf) · [Formal series](../D5/S3/Combinatorics/Permutation/Cayley/Song1212Series.lean)

## Triage

The structural determination of $\operatorname{Prim}(1212)$ and its use in (25) constitute the resolution. A closed scalar EGF or a finite scalar functional system remains open.

## ASSUMED-UNVERIFIED

Completeness of the literature search remains unverified.
