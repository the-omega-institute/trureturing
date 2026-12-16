---
slug: wang-wang-yang-2026-two-colored-f5
bibkey: wangwangyang2026generalizedtriangle
doi: 10.37236/14444
url: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.fixedSupportMaximum
---

# A five-vertex counterexample to the two-colored F5 bound

## Problem

Conjecture 23 of Wang, Wang, and Yang, *The Electronic Journal of
Combinatorics* **33**(4), #P4.18, §5, p. 22, takes positive $n$, $p\ge 2$, and layers
$\mathcal H_i\subseteq\binom{[n]}3$. If the colored sum has no $F_5$ whose
three selected edge copies use exactly two colors, the conjecture asserts

$$
\sum_{i=1}^p |\mathcal H_i|
\le \max\left\lbrace\binom n3,
p\left\lfloor\frac n3\right\rfloor
 \left\lfloor\frac{n+1}3\right\rfloor
 \left\lfloor\frac{n+2}3\right\rfloor\right\rbrace.
$$

The statement appears as Conjecture 5.2 in arXiv v2. It is a Tier 1
conjecture from the paper's concluding remarks.
[Journal](https://doi.org/10.37236/14444) ·
[arXiv v2](https://arxiv.org/html/2507.04579v2#S5.Thmthm2) ·
[Problem issue #44961](https://github.com/the-omega-institute/trureturing/issues/44961)

| Source clause | Lean counterpart |
| --- | --- |
| $n>0$ vertices, $p$ layers with $p\ge2$ | `Fin n`, `Fin p`, `0 < n`, and `2 ≤ p`. The change to zero-based labels is a relabeling. |
| A set of triples in each layer | `Fin p → KHypergraph 3 (Fin n)`. The `uniform` field enforces size three. |
| A copy of the pattern $abc,abd,cde$ | An embedding `Fin 5 ↪ Fin n` maps the three finite edges in `HasTwoColoredF5`. |
| The three selected edge copies use exactly two distinct colors | The set of the three layer choices has cardinality two. Each mapped edge belongs to its chosen layer. |
| The colored sum is free of such a copy | `¬ HasTwoColoredF5 H`. |
| Total and bound | `∑ i, (H i).edges.card` counts every edge once per containing layer. `Nat.choose`, natural division and `max` give the two displayed terms and their maximum. |

## Motivation

The conjecture proposes a hypergraph analogue of the paper's two-colored
Mantel theorem. Its terms count the complete triple system in a single layer
and the balanced complete tripartite 3-graph repeated in every layer.

## Gap

The bound misses five-vertex families whose layers have a common center. All
their edge copies can avoid the forbidden pattern even when repetition takes
the sum of layer sizes above both proposed terms.

## Route

For any finite support $U$, call an edge unused if it belongs to no injective
copy of $F_5$ in $U$. Among pairs of layers whose union is exactly $U$ and
whose colored sum avoids exactly-two-color $F_5$, the maximum total is

$$
|E(U)|+|\mathrm{unusedEdges}(U)|.
$$

The formula includes empty supports. If an $F_5$ in $U$ contains a doubled
edge, select available colors for its other two edges. Choose the opposite
color on the doubled edge when those colors agree, and either color when
they differ. This gives exactly two colors, so a feasible pair can double
only unused edges. The total counts the union and then the overlap. The
pair consisting of $U$ and its unused edges attains the bound. An
exactly-two-color copy would have to use a second-layer edge, which belongs
to no support copy.
[Fixed-support preregistration](https://github.com/the-omega-institute/trureturing/issues/44961#issuecomment-7781653084)

On vertices $0,1,2,3,4$, use the full star through $0$ as the support.
Its triples are $012,013,014,023,024,034$, and every vertex occurs.

Any embedding of $F_5$ into the selected edges would place $0$ in each of its
three image edges. Injectivity gives a single preimage of $0$ in all three
pattern edges. The first two pattern edges intersect in $\lbrace a,b\rbrace$,
which is disjoint from $\lbrace c,d,e\rbrace$. Thus every star edge is unused,
and `fixedSupportMaximum` supplies a feasible attaining pair consisting of
two copies of the star.

The sum is $6+6=12$. The two terms are $\binom{5}{3}=10$ and
$2\cdot1\cdot2\cdot2=8$. The conjecture would require $12\le 10$ for this pair.

## Falsifier

The route would fail if an injective image of the three pattern edges had a
common vertex, if the colored sum identified copies across layers, or if the
journal's quantifiers excluded $n=5$ or $p=2$. The pattern, layer-counting
convention and quantifiers in §5 give the conditions checked above.

## Evidence

The kernel-checked `fixedSupportMaximum` gives attainment and optimality for
two layers at every fixed support. The repeated star applies its attainment
conclusion at $n=5$ and $p=2$. The theorem uses the frozen `KHypergraph` record from
`ZhangThresholdIndependenceRefutation`. Its escape witness is the construction
of an exactly-two-color copy from a support copy with an edge in both layers.
[Lean](../D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.md) ·
[Library note](../Library/SetFamilies/wangwangyang2026generalizedtriangle.md)

## Triage

| Item | Evidence and scope |
| --- | --- |
| Conjecture 23 as printed | Refuted at $n=5$, $p=2$ by applying `fixedSupportMaximum`. The common center excludes every injective $F_5$ copy in the repeated star. |
| Exactly two layers, every $n\ge6$ | Proved. The greatest feasible total is $\binom n3$, attained by a complete first layer and an empty second layer. The support inequality counts ambient unused and missing triples within six-sets. A disjoint partition into three $F_5$ blocks bounds the unused partners of a missing triple. The other endpoint has at least six missing partners. Summing the local comparisons counts every triple $\binom{n-3}{3}$ times. |
| Large orders with $p\ge3$ | Open. The fixed-support optimum and the sharp bound above concern exactly two layers. |
| Related results | The paper's matching-constrained Turán theorem has its own hypotheses. Ordinary single-layer results and three-color rainbow results also concern different hypotheses. |

The two-layer theorem uses the color and copy conventions in the existing
Library note. [Lean](../D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.md) ·
[Library note](../Library/SetFamilies/wangwangyang2026generalizedtriangle.md) ·
[Two-layer problem #44988](https://github.com/the-omega-institute/trureturing/issues/44988)

### Literature status

The search recorded in #44961 covered arXiv, DataCite/Zenodo, Crossref, five
citing papers, and the repository's issues, pull requests and Lean sources.
That search found no exact prior refutation or competing repository owner.
OpenAlex showed one additional cited-by record outside the five inspected
papers. The adjacent rainbow statement concerns three distinct colors.
[Search scope in #44961](https://github.com/the-omega-institute/trureturing/issues/44961) ·
[Adjacent rainbow result](https://arxiv.org/html/2611.40048v1#S1.Thmthm7)

James, Lidický, and Mubayi derive the related lower estimate
$2\binom{n-3}{2}$ in §6.1. For positive $k$, an anchor of weight at least
$k+1$ and two completions of a fixed outside pair of weight at least $k$
would form an $F_5$ of weight at least $3k+1$. Their
$(F_5,3k+1)$-freeness hypothesis tests every copy in the complete triple
system, assigning weight zero to missing edges. The two-layer theorem
tests injective copies whose three edges are available in selected layers
with exactly two colors. In the support count, the anchor is unused and
the prospective completions only need to be in the support.
[Weighted Turán §2](https://arxiv.org/html/2610.39085v1#S2) ·
[Weighted Turán §6.1](https://arxiv.org/html/2610.39085v1#S6.SS1)

## ASSUMED-UNVERIFIED

Completeness of the literature search and worldwide priority remain unverified.
The additional OpenAlex cited-by record is outside the recorded search scope.
