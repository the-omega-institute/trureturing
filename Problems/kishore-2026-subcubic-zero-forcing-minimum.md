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

A strict failure must occur at white rank two or three. The rank-three inequality follows if each complement component passes the
bound using the full number (inom n2) of pairs and its own contributions
to successful triples and quadruples. The contributing component is unique
because it contains all but at most one of the white vertices. A certificate
for connected catalog coverage can be checked by deleting a vertex while
preserving connectivity, restoring every allowable neighborhood and
validating the relabelings. [Component reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.lean) · [Augmentation proof](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.lean)

The finite arithmetic bounds a violating core by nine vertices for
ambient order 11 and by eight for ambient orders 12 through 34,
provided the stated incidence and edge-deletion inequalities hold.
[Arithmetic reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.lean)

The exact standalone computation gives 35 as the minimum. A Lean proof
of minimality also needs the rank-two inequality, the component incidence
formulas, the bounds that reduce connected cores to bounded order, and the
instantiated catalog checks above order six. The augmentation checker covers
orders one through six in Lean.
