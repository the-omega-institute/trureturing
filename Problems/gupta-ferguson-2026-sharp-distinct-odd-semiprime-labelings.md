---
slug: gupta-ferguson-2026-sharp-distinct-odd-semiprime-labelings
bibkey: guptaferguson2026additiveenergy
doi: 10.48550/arXiv.2610.31807
url: https://arxiv.org/abs/2610.31807v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result
  - D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.sharp_iff_twisted_difference
---

# Sharp cyclic labelings at distinct odd semiprime orders

## Problem

Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song ask in Question 12.1 of *Additive energy and Fourier complexity of graphs* about replacing the Boolean constraints of Section 4 by a structural description. This dossier takes the clause “at orders with several distinct prime divisors” at orders $N=pq$ for distinct odd primes $p$ and $q$. [Question 12.1](https://arxiv.org/html/2610.31807v1#S12.Thmtheorem1)

For every simple graph $G$ with an edge and every fixed bijection $\pi$ from $\mathbb Z/N\mathbb Z$ to its vertices, is the labeling sharp in Definition 3.12 if and only if there exist a unit $a$ and a nonempty set $S\subseteq\mathbb Z/N\mathbb Z$ such that

$$
a^2=1,\qquad S=-aS,\qquad S\cap (1-a)(\mathbb Z/N\mathbb Z)=\varnothing,\qquad
G.\operatorname{Adj}(\pi x,\pi y)\ \Longleftrightarrow\ y-ax\in S\quad\text{for all }x,y?
$$

## Motivation

The power-of-two branch classifies sharpness with the labeling held fixed. At order $pq$, the Chinese remainder decomposition gives four unit orbits, so the corresponding structural question is whether one multiplier works across all active frequencies.

## Gap

Proposition 4.5 gives unit equivariance and multipliers on individual active orbits. Proposition 4.7 gives sufficiency of the twisted-difference construction, and Example 4.8 gives an instance at order 15. The branch requires uniform necessity across the active orbits and both primes. [Proposition 4.5](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem5) · [Proposition 4.7](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem7) · [Example 4.8](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem8)

## Route

Group the inverse Fourier expansion of the zero diagonal by frequency difference. The resulting zero fiber sums rule out the incompatible negative signs with singleton active fibers. In the mixed-sign case, the inverse transform has the real form $F(d,s)+H(t)$, with $d$ the first-coordinate difference and $s,t$ the second-coordinate sum and difference. For each fixed $d$, the latter two coordinates vary independently. If both summands varied, the sum would take at least three distinct values. Boolean adjacency then yields a single multiplier.

## Falsifier

A sharp fixed labeling with an edge at such an order whose adjacency admits no displayed twisted-difference form, or a graph obeying the displayed form whose labeling is nonsharp, would refute the equivalence.

## Evidence

The Lean equivalence `sharp_iff_twisted_difference` recovers $S$ from the first row. Symmetry gives $S=-aS$ and the zero diagonal gives disjointness. In the reverse direction the substitution $t=y-ax$ gives a character sum at $(aj-i)x$, which vanishes when $i\ne aj$. This proves column sparsity and sharpness. The equivalence includes disconnected graphs, singular adjacency and zero Fourier columns. [Classification Scribe](../Blueprint/D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.md)

## Triage

Classification theorem at products of two distinct odd primes. [Preregistration #44990](https://github.com/the-omega-institute/trureturing/issues/44990)

## ASSUMED-UNVERIFIED

Other composite orders in Question 12.1 lie outside this proposition, including even orders with an odd prime divisor, odd orders with two distinct prime divisors and a repeated factor, and odd orders with at least three distinct prime divisors. Forward-citation coverage for the selected branch was incomplete. [Preregistration #44990](https://github.com/the-omega-institute/trureturing/issues/44990)
