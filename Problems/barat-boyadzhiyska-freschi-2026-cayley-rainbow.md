---
slug: barat-boyadzhiyska-freschi-2026-cayley-rainbow
bibkey: baratboyadzhiyskafreschi2026rainbow
doi: 10.48550/arXiv.2609.11437
url: https://arxiv.org/abs/2609.11437v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence.cayley_adj_iff
---

# The general Cayley alternative of Question 6.7

## Problem

János Barát, Simona Boyadzhiyska and Andrea Freschi, *Rainbow connecting
2-colorings of super-Dirac graphs*, arXiv:2609.11437v1, Question 6.7,
page 12, ask:

> Does every circulant (or Cayley) graph G of minimum degree v(G)/2 + C for
> some constant C have a generator-based rc2-coloring?

The general Cayley alternative concerns a fixed finite group and
inverse-closed generating set. Page 11 requires the same color on all edges
corresponding to the same generator, and Remark 1.2 on page 2 requires
a two-edge path with opposite colors for every distinct nonadjacent pair.
[Definition](https://arxiv.org/pdf/2609.11437v1#page=11) ·
[Question](https://arxiv.org/pdf/2609.11437v1#page=12) ·
[Library note](../Library/GraphMetrics/baratboyadzhiyskafreschi2026rainbow.md)

| Published clause | Lean counterpart |
| --- | --- |
| Some absolute constant | `∃ C : ℝ` |
| Every finite Cayley presentation | `∀ (A : Type) [AddGroup A] [Fintype A] (S : Set A)` |
| Simple undirected connected Cayley graph | `0 ∉ S`, closure under negation, `(addCayley S).Connected` |
| Minimum degree at least half the vertex count plus the constant | Every vertex's neighbor-set cardinality, cast to the reals, is at least `(Fintype.card A : ℝ) / 2 + C` |
| Two-edge-coloring | `c : A → A → Fin 2`, symmetric on adjacent pairs |
| Same color for each generator | `∀ g ∈ S, ∀ u v, c u (u + g) = c v (v + g)` |
| Rainbow connecting | Each distinct nonadjacent pair has a common neighbor with distinct edge colors |
| Negative answer | `result : ¬ claim` |

The threshold interpretation follows the paragraph motivating a degree
increase by a small constant. The family also attains literal equality
for every natural surplus. In additive notation, `AddGroup` permits
noncommutative groups. The witness groups are abelian.

## Motivation

The paper's cyclic example at degree half the order has antipodes with
no generator-based rainbow path. The natural question is whether
increased degree removes this obstruction. The adjacency characterization
of finite abelian Cayley graphs gives a direct means of testing the
generator identity on two-edge walks.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/46328)

## Gap

The bounded arXiv and Crossref screen and repository ownership search in
the source note found no exact prior resolution. Theorem 2 of Li, Li and
Liu allows multiple colors along a generator cycle, so that method does
not satisfy the condition in Question 6.7.
[Earlier paper](https://arxiv.org/abs/1011.0827v3) ·
[Search scope](../Library/GraphMetrics/baratboyadzhiyskafreschi2026rainbow.md)

## Route

For a prescribed natural surplus \(k\), take a natural \(m\) with
\(2^m-1\ge k\), let \(H=(\mathbb Z/2\mathbb Z)^m\) and
\(A=\mathbb Z/4\mathbb Z\times H\), and choose
\(T\subseteq H\setminus\{0\}\) of cardinality \(k\).
The generator set is

$$
S=(\{1,3\}\times H)\cup(\{0\}\times T).
$$

The two layers are disjoint, the identity is excluded, and negation
preserves membership. Every vertex of odd first coordinate is adjacent
to zero. Every vertex of even first coordinate is reachable by two
steps through \((1,0)\), so the graph is connected and the set generates
the group. Translation by a vertex bijects the generators with its
neighbors. Thus the order is \(4\cdot 2^m\) and the common degree is
\(2\cdot 2^m+k\).

Write \(z=(2,0)\). Zero and \(z\) are distinct and nonadjacent.
A common neighbor \(u=(a,h)\) must have \(a=1\) or \(a=3\), since
\(a=0\) would make the second step have first coordinate two.
For each of these odd residues, \(2-a=a\) in \(\mathbb Z/4\mathbb Z\).
Since \(-h=h\) in \(H\), it follows that \(z-u=u\).
Both edges use the same generator and hence have equal colors.
Given any real threshold \(C\), choose a natural \(k\ge C\).
The corresponding graph satisfies the required degree bound and the
same obstruction.

## Falsifier

Failure of identity exclusion, inverse closure, connectedness, the exact
degree calculation, or the repeated generator on some two-edge route
would invalidate this family. A generator-based rc2-coloring of any
member would contradict the obstruction at the two specified vertices.

## Evidence

The Lean development uses `SimpleGraph.addCayley`,
`CayleySquare.cayley_adj_iff`, the finite cardinality of products and
function spaces, and a bijection from each neighborhood to the generator
finset. `exact_surplus` constructs the prescribed finite set, verifies
the real degree equality and gives the fixed nonadjacent pair and color
equality on every two-step route. It supplies the witness used by the
closed negative theorem `result : ¬ claim`.
[Lean module](../D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.md)

## Triage

Tier 1 published question (2026). The general fixed-presentation Cayley
alternative has a negative settlement with finite abelian witnesses of
every prescribed natural surplus and hence of unbounded real threshold.
The typed resolution is `Refuted`.

The circulant specialization of Question 6.7 is outside this settlement.
Its positive follow-up holds for all positive cyclic orders under one
absolute real degree threshold. [Circulant dossier](barat-boyadzhiyska-freschi-2026-circulant-rainbow.md)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search remains unverified.
