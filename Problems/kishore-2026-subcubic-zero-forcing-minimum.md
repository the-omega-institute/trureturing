---
slug: kishore-2026-subcubic-zero-forcing-minimum
bibkey: kishore2026zeroforcing
doi: 10.48550/arXiv.2612.21558
url: https://arxiv.org/html/2612.21558v1#S3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.order35_exists
---

# First log-concavity failure for a subcubic complement

## Problem

Find the smallest order of a finite simple graph whose complement has
maximum degree at most three and whose ordinary zero-forcing polynomial
fails log-concavity. The question follows Proposition 5 of Kishore,
arXiv:2612.21558v1, §3. Proposition 5 gives failures from order 36 onward.
Both connected and disconnected complements are in scope. [Preprint](https://arxiv.org/html/2612.21558v1#S3) · [Issue #44629](https://github.com/the-omega-institute/trureturing/issues/44629)

## Upper bound

On vertices $0,\ldots,34$, take a complement with a cycle
$0,1,2,3,0$, edges $04$ and $15$, nine disjoint paths on three vertices
and one disjoint edge. The number $c_j$ counts initially white sets of
size $j$ whose complementary blue set forces the whole graph. The white
counts are $(1,35,585,190,62)$ followed by zeros. At rank three,
$190^2=36100<36270=585\cdot62$. [Lean witness](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.lean)

## Lower bound

A strict failure must occur at white rank three and needs at least five
vertices. The rank-two inequality holds for ordinary zero forcing on
every finite simple graph. The rank-three inequality follows if each
complement component passes the bound using the full number
$\binom n2$ of pairs and its own contributions to successful triples and
quadruples. At either rank the contribution is the internal count plus
the outside vertex count times the number of successful internal
residues with a common complement neighbor. The residue is an eligible
pair for a triple and a productive triple for a quadruple.
[Rank and component reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.lean) · [Component formulas](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.lean)

A certificate for connected catalog coverage can be checked by deleting
a vertex while preserving connectivity, restoring every allowable
neighborhood and validating the relabelings.
[Augmentation proof](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.lean)

The finite arithmetic bounds a violating core by nine vertices for
ambient order 11 and by eight for ambient orders 12 through 34,
provided the stated incidence and edge-deletion inequalities hold.
[Arithmetic reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.lean)

For ambient order at least five, the internal counts start from every
component singleton and use sources in the component at each further
step. A productive triple has a unique center. Lean checks the
quadruple upper bound and the multiplicity and incidence bounds for
productive pairs. [Internal recursion and incidence bounds](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.lean)

The exact standalone computation gives 35 as the minimum. In Lean, the
minimum follows conditionally from the component score inequality for
every subcubic complement at each ambient order from five through 34.

For a component of order $m$ at ambient order $n$, let $q$ count eligible
pairs, $s$ count pairs in productive triples, $t$ count productive
triples, and $x,y$ be the component contributions at ranks three and
four. The remaining hypotheses of the arithmetic reduction are

- $(n-12)s+13t\le x+(12-n)s$ and $(n-9)q+4t\le x$, with subtraction
  in the natural numbers.
- $m+t\le q+2+\lfloor t/4\rfloor$ when the component has a strict
  score violation. The proof uses the bound of two connected components
  for the eligible-pair graph, followed by deletions preserving that
  connectivity.

For every connected subcubic core of order at most ten and each ambient
order $\max(5,m)\le n<35$, the catalog route must prove
$\binom n2 y\le x^2$ for its ambient component counts. This requires
transporting the internal recursion and outside-extension formulas to
the catalog representatives and checking the scores in Lean. The
augmentation certificates currently cover connected orders one through
six.
