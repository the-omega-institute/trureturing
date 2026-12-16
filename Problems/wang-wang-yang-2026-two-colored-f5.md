---
slug: wang-wang-yang-2026-two-colored-f5
bibkey: wangwangyang2026generalizedtriangle
doi: 10.37236/14444
url: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result
---

# A five-vertex counterexample to the two-colored F5 bound

## Problem

Conjecture 23 of Wang, Wang, and Yang, *The Electronic Journal of
Combinatorics* **33**(4), #P4.18, §5, p. 22, takes $p\ge 2$ and layers
$\mathcal H_i\subseteq\binom{[n]}3$. If the colored sum has no $F_5$ whose
three selected edge copies use exactly two colors, the conjecture asserts

\[
\sum_{i=1}^p |\mathcal H_i|
\le \max\!\left\{\binom n3,\,
p\left\lfloor\frac n3\right\rfloor
 \left\lfloor\frac{n+1}3\right\rfloor
 \left\lfloor\frac{n+2}3\right\rfloor\right\}.
\]

The statement has no lower bound on $n$ and appears as Conjecture 5.2 in
arXiv v2. It is a Tier 1 conjecture from the paper's concluding remarks.
[Journal](https://doi.org/10.37236/14444) ·
[arXiv v2](https://arxiv.org/html/2507.04579v2#S5.Thmthm2) ·
[Preregistration #44961](https://github.com/the-omega-institute/trureturing/issues/44961)

| Source clause | Lean counterpart |
| --- | --- |
| $n$ vertices, $p$ layers with $p\ge2$ | `Fin n`, `Fin p`, and `2 ≤ p` in `claim`. The change to zero-based labels is a relabeling. |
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

On vertices $0,1,2,3,4$, take the full star through $0$ in each of the two
layers. Its triples are $012,013,014,023,024,034$. Every vertex occurs, and
each of the six triples contributes one copy per layer.

Any embedding of $F_5$ into the selected edges would place $0$ in each of its
three image edges. Injectivity gives a single preimage of $0$ in all three
pattern edges. The first two pattern edges intersect in $\{a,b\}$, which is
disjoint from $\{c,d,e\}$. The private theorem `repeated_star_free` proves the
resulting contradiction and supplies the freeness premise in `result`.

The sum is $12$. The two terms are $\binom53=10$ and $2\cdot1\cdot2\cdot2=8$.

## Falsifier

The route would fail if an injective image of the three pattern edges had a
common vertex, if the colored sum identified copies across layers, or if the
journal's quantifiers excluded $n=5$ or $p=2$. The pattern, layer-counting
convention and quantifiers in §5 give the conditions checked above.

## Evidence

The kernel-checked `result` negates the entire `claim`. It uses the frozen
`KHypergraph` record from `ZhangThresholdIndependenceRefutation`, and the
private freeness proof and finite comparison discharge the two substantive
obligations on the same witness. The admission basis is the refutation of the
preregistered external problem. [Lean](../D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.md) ·
[Library note](../Library/Combinatorics/wangwangyang2026generalizedtriangle.md)

## Triage

| Item | Evidence and scope |
| --- | --- |
| Conjecture 23 as printed | Refuted in Lean at $n=5$, $p=2$. The common center excludes every injective $F_5$ copy in the repeated star. |
| A version restricted to sufficiently large $n$ | Unresolved in the inspected sources. The checked witness applies at $n=5$. |
| Related results | The paper's matching-constrained Turán theorem has its own hypotheses. Ordinary single-layer results and three-color rainbow results also concern different hypotheses. |

### Literature status

The search recorded in #44961 covered arXiv, DataCite/Zenodo, Crossref, five
citing papers, and the repository's issues, pull requests and Lean sources.
That search found no exact prior refutation or competing repository owner.
OpenAlex showed one additional cited-by record outside the five inspected
papers. The adjacent rainbow statement concerns three distinct colors.
[Search scope in #44961](https://github.com/the-omega-institute/trureturing/issues/44961) ·
[Adjacent rainbow result](https://arxiv.org/html/2611.40048v1#S1.Thmthm7)

## ASSUMED-UNVERIFIED

Completeness of the literature search and worldwide priority remain unverified.
The additional OpenAlex cited-by record is outside the recorded search scope.
