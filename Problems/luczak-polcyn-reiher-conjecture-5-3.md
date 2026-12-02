---
slug: luczak-polcyn-reiher-conjecture-5-3
bibkey: luczak2024strongbrandtthomasse
doi: 10.48550/arXiv.2406.10745
url: https://arxiv.org/abs/2406.10745v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3
---

# Łuczak–Polcyn–Reiher Conjecture 5.3

## Problem

Tomasz Łuczak, Joanna Polcyn, and Christian Reiher ask in *Strong
Brandt–Thomassé Theorems*, arXiv:2406.10745v1, page 37:

> There is a finite maximal triangle-free graph $G$ satisfying $\mathcal D_3$ but not $\mathcal D_4$.

[Conjecture 5.3](https://arxiv.org/pdf/2406.10745v1#page=37) · [Definition 1.1](https://arxiv.org/pdf/2406.10745v1#page=3) · [Preregistration #37157](https://github.com/the-omega-institute/trureturing/issues/37157)

| Source clause | Lean counterpart |
| --- | --- |
| There is a finite simple graph | The existential witness has type `SimpleGraph (Fin 16)`. |
| Maximal triangle-free | `Maximal (fun H => H.CliqueFree 3) G` under edge inclusion on the given vertex set. |
| For each $1\le m\le k$, take any $3m$ vertices with repeats allowed | `HasD` quantifies over all `x : Fin (3 * m) → V` under the two bounds on `m`. |
| Some vertex sees at least $m+1$ positions | `HasD` filters `Finset.univ` on the position type by adjacency to the chosen vertex. |
| Satisfies $\mathcal D_3$ and fails $\mathcal D_4$ | `HasD G 3 ∧ ¬ HasD G 4`. |

## Motivation

The sequence conditions strengthen with their index. Conjecture 5.3 asks
whether the step from three to four is strict even on finite maximal
triangle-free graphs.

## Gap

Theorem 5.8 of the paper supplies an infinite separation. The finite
conjecture requires a graph satisfying both properties on a finite carrier.
The bounded literature and formalization search recorded in the
preregistration found no earlier finite settlement. The graph and its
strongly regular parameters are established mathematics.

## Route

The XOR connection set is $\{1,2,4,8,15\}$. The integer adjacency
matrix has row sum five and satisfies $A^2=3I-2A+2J$. The off-diagonal
entries count common neighbors and imply maximal triangle-freeness.
For a sequence with multiplicities $a$, an assumed bound of $m$ on each
adjacent-position count gives $b=m\mathbf1-Aa\ge0$ with $\sum b=m$ and
$3a+2b+Ab=m\mathbf1$. At $m=1,2$ all multiplicities would be zero.
At $m=3$ the induced graph on the three positive-deficit vertices
would have degree one everywhere, violating handshaking. The twelve
positions mapped to vertices $4$ through $15$ witness the failure at
$m=4$.

## Falsifier

An offending sequence of length $3$, $6$, or $9$ for this graph would
have every adjacent-position count at most $1$, $2$, or $3$,
respectively. Such a sequence would give a nonnegative integer deficit
satisfying the same coordinate and sum laws. A vertex adjacent to
five or more of the twelve displayed positions would invalidate the
failure witness.

## Evidence

The settling theorem is
`D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3`.
The proof uses Mathlib's adjacency matrix, fiberwise count, and degree-sum
formulas. Kernel computation covers the fixed XOR graph identities and
the fixed twelve-position sequence.

## Triage

First-tier external conjecture. The proved separation answers the paper's
question about whether $\mathcal D_3$ suffices for the same class of finite
maximal triangle-free graphs as $\mathcal D_4$. The proof identifies the
integer deficit and the parity constraint on its support as the mechanism
for $\mathcal D_3$. Minimum witness order remains unresolved here.

## ASSUMED-UNVERIFIED

Literature completeness and independent priority remain unverified. The
preregistration records the scope of the source and prior-solution checks.
[Preregistration #37157](https://github.com/the-omega-institute/trureturing/issues/37157)
