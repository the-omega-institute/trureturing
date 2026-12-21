---
slug: barat-boyadzhiyska-freschi-2026-cayley-rainbow
bibkey: baratboyadzhiyskafreschi2026rainbow
doi: 10.48550/arXiv.2609.11437
url: https://arxiv.org/abs/2609.11437v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence.cayley_adj_iff
---

# Generator-based rainbow two-colorings in Question 6.7

## Problem

János Barát, Simona Boyadzhiyska and Andrea Freschi, *Rainbow connecting
2-colorings of super-Dirac graphs*, arXiv:2609.11437v1, Question 6.7,
page 12, ask:

> Does every circulant (or Cayley) graph G of minimum degree v(G)/2 + C for
> some constant C have a generator-based rc2-coloring?

The circulant alternative concerns the fixed presentation on
\(\mathbb Z/n\mathbb Z\) for every positive \(n\), with an arbitrary
inverse-closed set of nonzero generators. A single real constant \(C\)
must work when the minimum degree is at least \(n/2+C\).
The Lean endpoint `CirculantRainbow.result` quantifies over exactly these
orders using `[NeZero n]` and takes `S : Set (ZMod n)`. Its hypotheses
are `0 ∉ S`, closure under negation and `(n : ℝ) / 2 + C ≤ (S.ncard : ℝ)`.
For each such presentation, vertex count is \(n\) by `ZMod.card`, and
every neighbor set has cardinality \(|S|\) by `CayleyGridDegree.cayley_regular`
and `SimpleGraph.ncard_neighborSet`. The conclusion uses the original
`GeneratorBasedRC2 S` predicate described below. The theorem needs no
separate connectedness hypothesis.
[Circulant issue](https://github.com/the-omega-institute/trureturing/issues/46350)

The general Cayley alternative concerns a fixed finite group and
inverse-closed generating set. Page 11 requires the same color on all edges
corresponding to the same generator, and Remark 1.2 on page 2 requires
a two-edge path with opposite colors for every distinct nonadjacent pair.
[Definition](https://arxiv.org/pdf/2609.11437v1#page=11) ·
[Question](https://arxiv.org/pdf/2609.11437v1#page=12) ·
[Library note](../Library/GraphMetrics/baratboyadzhiyskafreschi2026rainbow.md)

| General Cayley clause | Lean counterpart |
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

### Circulant case

For a shift \(t\), let \(R(t)\) count the ordered two-generator
representations of \(t\). At degree at least \(n/2+C\), every shift has
\(R(t)\ge 2C\). For each nonzero missing shift, a greedy packing gives
at least \((R(t)-2)/8\) disjoint pairs of distinct inverse classes.
It suffices to color the inverse classes so that every missing shift
has a representation whose two classes have different colors.

If at most \(25r\) missing shifts have \(R(t)\le r\) for every \(r\),
fair independent colors and exponential decay in \(R(t)\) make the
sum of failure probabilities smaller than one for sufficiently large
\(C\). Otherwise choose the largest violating \(r\). The exceptional
shifts complement a nearby symmetric half-set whose full period
subgroup has size \(m>50C\). Color by membership in that half-set
and independently flip each inverse-class color with probability
\(m^{-1/2}\). Complementing shifts lie in one coset and start with
opposite colors on each representation. Their contribution is at
most \(16/m\). The other shifts have \(R(t)>m/25\) and satisfy the
linear level bound above the maximal cutoff. Their contribution is at
most \(921600m\exp(-\sqrt m/2400)\). One absolute natural threshold
makes both cases work, and its real cast supplies the published clause.

### General Cayley case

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

The circulant endpoint is
`D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result`.
It uses the two-step packing, the shift-coloring equivalence, translation
stability and coset rounding, the full-period structure theorem,
the finite product-color model, and the exponential tail bound.
The endpoint accepts arbitrary sets and uses finite sets internally.
[Lean module](../D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.md)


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

Tier 1 published question (2026). The typed resolution is `Proved` for
the circulant alternative. The general fixed-presentation Cayley
alternative is refuted by finite abelian witnesses of every prescribed
natural surplus and hence of unbounded real threshold.

### What the settlement shows

For cyclic groups, the number of solutions of \(2x=t\) is at most two,
which permits many usable disjoint inverse-class pairs. Shifts with few
representations are controlled by the periodic half-set and its
complementing coset. The fixed-presentation Cayley counterexamples use
product groups with an obstructed pair for which every two-edge route
repeats a generator. The positive theorem settles the circulant clause
for every positive order. The least sufficient constant remains open.
The finite obstruction recorded in issue #46350 excludes \(C\le 1\).
The two settlements concern the generator-based condition of Question 6.7.
[Circulant issue](https://github.com/the-omega-institute/trureturing/issues/46350)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search remains unverified.
