---
slug: chandran-sahoo-question-3-1
bibkey: chandransahoo2025boxicityzerodivisorgraphs
doi: 10.48550/arXiv.2505.12376
url: https://arxiv.org/abs/2505.12376v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result
---

# Chandran–Sahoo Question 3.1

## Problem

> Is it possible to show $\Omega(\log N) \leq \operatorname{cub}(\Gamma(\mathbb Z_N)) \leq O(a + \log N)$.

Here $a$ counts distinct prime factors of $N$. The refutation addresses
the eventual upper bound. [Question 3.1, arXiv:2505.12376v1, §3](https://arxiv.org/pdf/2505.12376v1#page=10) · [Preregistration #38955](https://github.com/the-omega-institute/trureturing/issues/38955)

## Motivation

The question asks how much extra dimension the cube representation
requires after the paper gives boxicity and threshold dimension bounds.

## Gap

An eventual uniform estimate would require one constant to control
cubicity divided by $a+\log N$ for every sufficiently large modulus.

## Route

Use $N=P^3$ for the product $P$ of the first $a\geq 2$ primes. For
each prime $p_i$ the residues $P(P/p_i)+P^2t$, $0\leq t<P$, form a
part. Their nonzero common annihilator is $P^2$. Their products vanish
across parts and are nonzero within each part. They induce a complete
$a$-partite graph with $P$ vertices in each part.

## Falsifier

Every unit-cube representation of the full graph in dimension $d$
restricts to the induced graph and satisfies $P^a\leq 2^d$.
For any proposed natural constant $C$ and cutoff $N_0$, set
$a=5C+N_0+2$. The modulus exceeds the cutoff. A dimension at most
$C(a+\lceil\log_2 N\rceil)$ would give
$2^d\leq P^{5C}<P^a$.

## Evidence

`D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result`
negates the eventual upper bound. Its claim quantifies over all natural
constants and cutoffs and expresses the bound by the existence of a
representation in the allowed dimension. Normalizing closed cubes of
common positive side length gives the distance predicate in Lean.
An induced three-vertex path excludes a common zero side length.
Base change, the ceiling estimate, and rounding up cover arbitrary
fixed logarithm bases greater than one and nonnegative real constants.

## Triage

First-tier external question. The arithmetic embedding supplies the
counterexample family. The geometric lower bound uses the classical
multipartite argument of Roberts.

## ASSUMED-UNVERIFIED

Publication priority for the residue embedding and the refutation
remains unverified. [Search scope](https://github.com/the-omega-institute/trureturing/issues/38955)
