---
slug: caro-tuza-zarb-2026-question-two
bibkey: carotuzazarb2026exactness
doi: 10.48550/arXiv.2605.22077
url: https://arxiv.org/abs/2605.22077v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation.result
---

# The four-vertex matching refutes Caro–Tuza–Zarb Open Problem 2

## Problem

In *Induced/Incomparable versus Ramsey*, Yair Caro, Zsolt Tuza and Christina
Zarb ask whether $f(H)\le R(H,K_k)$ holds for every simple graph $H$ on
$k\ge3$ vertices other than the complete graph $K_k$ and the edgeless graph
$E_k$. Here $f(H)$ is the largest order of an $H$-exact host. Exactness requires
at least $k$ vertices in the host, and every induced $k$-vertex graph must be
isomorphic to $H$ or incomparable with $H$ under spanning subgraph containment
in both directions. The Ramsey number uses ordinary subgraph containment.
[Definitions](https://arxiv.org/html/2605.22077v2#S1) · [Open Problem 2, v2](https://arxiv.org/html/2605.22077v2#S7.I1.i2)

## Motivation

The proposed bound would force every exact host to have order at most the
ordinary Ramsey threshold. The authors’ small-order table already gives
$f(K_2\sqcup K_1)=4$, so the printed claim can be tested by computing
$R(K_2\sqcup K_1,K_3)$. The table’s $g(H)$ column concerns
$R(H,\overline H)$.
[Section 2, Observation 7](https://arxiv.org/html/2605.22077v2#S2.I1.i7)

## Gap

Both arXiv versions include $k=3$ without excluding the single-edge triple.
The planning issue reports that the accessible text of the citing preprint
*The strong (non-induced) Turán numbers* does not state this refutation and
that its repository search found no previous formal delivery for Question 2.
[Open Problem 2, v1](https://arxiv.org/html/2605.22077v1#S7.I1.i2) ·
[Open Problem 2, v2](https://arxiv.org/html/2605.22077v2#S7.I1.i2) ·
[Planning issue #42537](https://github.com/the-omega-institute/trureturing/issues/42537) ·
[Citing preprint](https://arxiv.org/html/2609.29304)

## Route

Relabel each finite graph of order $n$ on `Fin n`. The range of
`e : Fin k ↪ Fin m` is a $k$-vertex subset, and `G.comap e` is its induced
graph written on `Fin k`. Thus `Exact H G` requires `k ≤ m` and, for every
such `e`, either `Nonempty (H ≃g G.comap e)` or both `¬ (H ⊑ G.comap e)` and
`¬ (G.comap e ⊑ H)`. Mathlib’s `⊑` is ordinary containment by an injective
edge-preserving map, which may send a nonedge to an edge. In the two
incomparability tests both vertex sets have order $k$, so those injections
are bijective and give spanning containment.
[Pinned Mathlib containment](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L233)

`RamseyGood H r` means that every `G : SimpleGraph (Fin r)` satisfies
`H ⊑ G` or `Kₖ ⊑ Gᶜ`, with `Kₖ` represented by `⊤` on `Fin k`. A larger
graph restricts to a graph on $r$ vertices, and either resulting copy
composes with inclusion into the graph or its complement. Hence goodness is
upward closed. Finite Ramsey theory ensures a good order exists, and the
least one is $R(H,K_k)$. For a fixed host order $m$, a bound $m\le r$ for
every good $r$ applies in particular at $R(H,K_k)$. Conversely,
$m\le R(H,K_k)$ implies $m\le r$ for every good $r$ by minimality.
The graph $H$ itself is exact, and Theorem 4.2 gives the finite maximum
$f(H)$ for the admissible patterns, so the bound for each exact host at the
least good order is equivalent to $f(H)\le R(H,K_k)$.
[Ramsey formulation](https://arxiv.org/html/2605.22077v2#S1) ·
[Theorem 4.2](https://arxiv.org/html/2605.22077v2#S4.Thmtheorem2)

Take $H=K_2\sqcup K_1$ on `Fin 3` with sole edge $\{0,1\}$, and
$M=2K_2$ on `Fin 4` with edges $\{0,1\}$ and $\{2,3\}$. The edge
$\{0,1\}$ gives $H\ne E_3$, and the missing edge $\{0,2\}$ gives
$H\ne K_3$. Every three vertices of $M$ contain both endpoints of one
matching edge and exactly one endpoint of the other. Each induced triple is
therefore isomorphic to $H$, proving `Exact H M` and $f(H)\ge4$. The authors’
table gives the exact value $4$.
[Section 2, Observation 7](https://arxiv.org/html/2605.22077v2#S2.I1.i7)

In any three-vertex graph with an edge, map the endpoints of the edge of $H$
to the endpoints of that edge and the remaining vertex to the third vertex.
This supplies an ordinary copy even if that third vertex is adjacent to
either endpoint. An edgeless triple instead has complete complement. Thus
`RamseyGood H 3` holds. Every smaller order fails since either copy would
require an injection of three vertices, so $R(H,K_3)=3$. The proposed
bound at this host and good order yields $4\le3$.

## Falsifier

The witness must satisfy both pattern exclusions, the exact-host condition
at $m=4$, and the Ramsey condition at $r=3$ for every graph of order three.
The edge and missing edge check the exclusions. Every induced triple of the
matching takes the isomorphism branch of exactness. The edge-or-edgeless
argument exhausts the Ramsey cases and uses ordinary containment, as
required by the source.

## Evidence

In the sibling Lean module `D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation`,
`claim : Prop` quantifies over all `k` and `H : SimpleGraph (Fin k)` with
`3 ≤ k`, `H ≠ ⊤` and `H ≠ ⊥`. For all `r` with `RamseyGood H r` and all
`m` and `G : SimpleGraph (Fin m)` with `Exact H G`, it asserts `m ≤ r`.
The theorem is literally `result : ¬ claim`. Its proof uses finite
relabeling for the matching triples and extends the endpoints of an
arbitrary edge to an injection on `Fin 3`. The edgeless case uses the
complete complement. The least-order equivalence and the published exact
value of $f(H)$ are given in prose, while `result` uses the order-four
host and goodness at order three directly.

## Triage

Tier 1 external question. The counterexample refutes the entire printed
universal bound.

## ASSUMED-UNVERIFIED

Priority beyond the sources recorded in the planning issue is unverified.
The exact value $f(K_2\sqcup K_1)=4$ is due to Caro, Tuza and Zarb.
[Planning issue #42537](https://github.com/the-omega-institute/trureturing/issues/42537) ·
[Published value](https://arxiv.org/html/2605.22077v2#S2.I1.i7)
