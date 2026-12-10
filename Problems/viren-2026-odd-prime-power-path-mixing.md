---
slug: viren-2026-odd-prime-power-path-mixing
bibkey: viren2026uniformaveragemixing
doi: 10.48550/arXiv.2612.12347
url: https://arxiv.org/html/2612.12347v1#S7.p3.1
triage: theorem
motivation_gids:
  - D5/S3/Fourier/WeightedPhaseRelationLattice
  - D5/S3/Quantum/Walks/VirenP8/Support.result
---

# Uniform average mixing on paths at odd prime-power moduli

## Problem

Shourya Viren asks in Section 7, “In particular, is there an obstruction that is not a parity collision, or an infinite family of moduli outside (K1) with a uniform construction?” The instance here is the infinite-family alternative, with one construction for the odd prime-power moduli of exponent at least three. [Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## Motivation

Writing $q=N+1$ for a path on $N$ vertices, Kang's (K1) covers powers of two, primes and twice primes. The moduli $p^a$ for odd primes $p$ and $a\ge3$ lie outside (K1) and have no parity collisions. Viren's classification through $q=64$ identifies feasible individual moduli. The uniform construction addresses arbitrarily large path orders. [Kang, Theorems S18 and S24](https://arxiv.org/html/2609.14463v1#Thmtheorem18) · [Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## Gap

The question asks for a single proof over an infinite family. The integer relations among the path frequencies restrict the phases attainable by the walk, so the cosine moments must be realized on that constrained orbit. The bounded literature and repository search is recorded in the planning issue. [Issue #42879](https://github.com/the-omega-institute/trureturing/issues/42879)

## Route

1. The integer relations on the even-index frequencies are the folded block relations modulo $p^{a-1}$. They identify the positive-time orbit closure by product-one constraints on the corresponding circle coordinates.
2. The finite law on this torus has a stretched negative conjugate moment for every distinct pair and zero nonconjugate moment for every pair. Taking real parts gives the stretched target on the product index.
3. Zero lies in the relative interior of the cosine-moment convex hull. The stretch and positive-time orbit density give a positive law realizing the target at actual times. The product index has $m^2$ coordinates, so Carathéodory gives the support bound.
4. Cosine evenness, mass one and symmetry recover every difference and sum moment. The path projectors convert these moments to $J/N$.

## Falsifier

For each odd prime $p$ and integer $a\ge3$, set $q=p^a$, $N=q-1$ and $m=N/2$. With $A$ the adjacency matrix of the path on $N$ vertices, there must exist $1\le k\le m^2+1$ distinct positive real times $t_j$ and strictly positive real weights $w_j$ satisfying
$\sum_j w_j=1$ and $\sum_j w_j |(\exp(i t_j A))_{uv}|^2=1/N$ for every pair of vertices $u,v$.
A single modulus in this range failing this law would refute the assertion.

## Evidence

`D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result` proves the statement for all primes and exponents in the stated range. The final spectral step uses the matrix exponential of the native path adjacency. [Viren, Proposition 2.5](https://arxiv.org/html/2612.12347v1#S2.Thmtheorem5)

## Triage

The theorem supplies the infinite family requested in Section 7. The full equivalence in Conjecture 1.5 and minimum support sizes remain separate questions. [Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search recorded in issue #42879 remains unverified. [Issue #42879](https://github.com/the-omega-institute/trureturing/issues/42879)
