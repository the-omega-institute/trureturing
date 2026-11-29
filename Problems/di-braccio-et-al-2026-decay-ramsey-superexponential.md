---
slug: di-braccio-et-al-2026-decay-ramsey-superexponential
bibkey: dibraccio2026decayramsey
doi: 10.48550/arXiv.2610.20577
url: https://arxiv.org/abs/2610.20577v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result
---

# Superexponential Decay-Ramsey sequences

## Problem

Di Braccio, Griffiths, Noohi and Versteegen, *Decay-Ramsey Sequences*,
arXiv:2610.20577v1, §1, p. 3, after Proposition 1.5, ask:

> Does there exist a sequence $\mathbf a$ with $a_i=i^{-\Omega(i)}$ with $\mathbf a\not\to K_3$?

The target is one positive, non-increasing sequence with sum greater than
one. Some $\delta>0$ and $I\ge2$ must satisfy $a_i\le i^{-\delta i}$
for every $i\ge I$, which also implies that the sum is finite. For every
$N_0$ there must exist $n\ge\max(N_0,2)$ and a colouring of $E(K_n)$ with
positive integer labels and no monochromatic triangle. For every $i\ge1$
the colour class must have at most $a_i\binom n2$ edges.

## Motivation

The question asks whether rapid decay alone can force a monochromatic
triangle when the total mass available to early colours exceeds one.

## Gap

For each exponential decay rate $0<\beta<1$, Proposition 1.5 gives a
constant $C>0$ such that the profile $a_i=C\beta^i$ admits bounded colourings
with no monochromatic triangle at arbitrarily large orders. The following
question asks whether such colourings exist for a single profile with
superexponential decay $a_i=i^{-\Omega(i)}$.

## Route

Apply the eventual lower logarithmic bound for multicolour triangle Ramsey
numbers with $\varepsilon=1/24$. For dyadically growing $r_j$ above its
threshold, take an $r_j$-colouring of $K_{m_j}$ with no monochromatic triangle,
where $m_j=r_j^{r_j/4}$.
Assign a finite-product edge the colour of the first coordinate in which
its endpoints differ, with disjoint palettes for the coordinates.

The first differing coordinate of a monochromatic triangle would be the
same for all three edges, giving a triangle in a factor. For a palette
with $P$ prefixes and total order $N$, its edges lie in $P$ complete
fibres of size $N/P$. These fibres contain exactly
$P\binom{N/P}{2}$ edges in total. Their relative edge count is
$(N-P)/(P(N-1))\le 1/P$.

Put $a_i=1/P$ throughout that palette, with $P$ determined by the entire
infinite list of factors. Colours beyond the finite product use zero edges.
The first palette gives total mass greater than one. After the first palette,
if $r$ is the size of the previous palette then $i\le 4r\le r^2$ and
$\log P\ge(r/4)\log r\ge(i/32)\log i$. This gives summability by
geometric comparison.

## Falsifier

A defect in any source quantifier or any one of the density, triangle
avoidance, sequence or unbounded-order clauses invalidates the proposed witness.

## Evidence

Lean checks `DecayRamsey.result : DecayRamsey.claim` with axiom closure
`Classical.choice`, `Quot.sound`, and `propext`. The exact target and
supplier are recorded in
[preregistration #35589](https://github.com/the-omega-institute/trureturing/issues/35589).
The Ramsey input comes from OpenAI, *Ten Proofs*, Chapter 9, Theorem 1.1,
via the matching LeanPool port.

## Triage

The proof route uses disjoint palettes to preserve triangle avoidance and
uniform prefix fibres to bound each palette. The classification of
Decay-Ramsey sequences in Question 1.1 remains open in this dossier.

## ASSUMED-UNVERIFIED

The argument supplies the decay exponent $1/32$. Sharpness of this exponent
and the full range of profiles supported by the construction remain unverified.
