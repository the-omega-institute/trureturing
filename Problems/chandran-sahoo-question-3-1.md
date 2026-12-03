---
slug: chandran-sahoo-question-3-1
bibkey: chandransahoo2025boxicityzerodivisorgraphs
doi: 10.48550/arXiv.2505.12376
url: https://arxiv.org/abs/2505.12376v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression
---

# Chandran–Sahoo Question 3.1

## Problem

> Is it possible to show $\Omega(\log N) \leq \operatorname{cub}(\Gamma(\mathbb Z_N)) \leq O(a + \log N)$.

Here $a$ counts distinct prime factors of $N$. The refutation addresses
the eventual upper bound. [Question 3.1, arXiv:2505.12376v1, §3](https://arxiv.org/pdf/2505.12376v1#page=10) · [Preregistration #38955](https://github.com/the-omega-institute/trureturing/issues/38955)

## Motivation

The question asks how much extra dimension the cube representation
requires after the paper gives boxicity and threshold dimension bounds.
The frozen DJS natural compression module gives a related description
of adjacency through classes of zero divisors.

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
negates the eventual upper bound. The typed Scribe resolution binds the
result to this dossier and the canonical frozen state records its declaration
identity. The claim requires one natural constant and one natural cutoff such that
every modulus at least two and at least the cutoff admits a unit-cube
representation within the stated dimension bound, and the proof
produces a violating modulus for every proposed pair. Normalizing closed cubes of
common positive side length gives the distance predicate in Lean.
An induced three-vertex path excludes a common zero side length.
Base change, the ceiling estimate, and rounding up cover arbitrary
fixed logarithm bases greater than one and nonnegative real constants.

## Triage

First-tier external question. The counterexample family is proved in
Lean using explicit residues and the classical multipartite argument
of Roberts.

A second derivation follows from the published gcd classes. For a product $P$ of distinct odd primes, put
$d_i=P^2/p_i$. Chattopadhyay, Patra and Sahoo’s 2019 Lemmas 2.3–2.4 and
2.7 give complete adjacency across these classes because $P^3$ divides
$d_i d_j$ for $i\ne j$, and independence within each class because
$P^3$ does not divide $d_i^2$. Young’s 2015 Proposition 2.1 gives
$|A_{d_i}|=\varphi(Pp_i)=p_i\varphi(P)$. Each class has at least
$\sqrt P$ vertices since $p-1\geq\sqrt p$ for every odd prime $p$.
The multipartite lower bound gives cubicity at least
$(a/2)\log_2 P$. Since $a\leq\log_2 P$, the ratio to
$a+\log_2(P^3)$ is at least $a/8$ and grows without bound.
[2019 decomposition](https://arxiv.org/pdf/1903.07841v1#page=3) · [Young 2015](https://doi.org/10.2140/involve.2015.8.753)

## ASSUMED-UNVERIFIED

The gcd decomposition and class counts are credited to their published
authors. The asymptotic contradiction above is a deduction from those
results and Roberts’s classical bound. The reviewed literature contained
no earlier explicit statement of the cubicity refutation. Publication
priority remains unverified.
[Question and preregistration](https://github.com/the-omega-institute/trureturing/issues/38955)
