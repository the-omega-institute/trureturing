---
slug: ilic-2026-problem-35-simple-line-randic
bibkey: ilic2026linegraphrandic
doi: 10.48550/arXiv.2612.04870
url: https://arxiv.org/pdf/2612.04870v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Incidence/LineGraphReconstruction.exists_unique_line_graph_lift
---

# The Randić index of simple line graphs can fall below one quarter of their order

## Problem

Aleksandar Ilić asks, “Does $R(L(F)) > |E(F)|/4$ hold for every connected simple graph $F$ with at least two edges?” [Problem 3.5, second question, p. 5](https://arxiv.org/pdf/2612.04870v1)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Every finite connected simple graph | A finite vertex type with a Mathlib SimpleGraph satisfying Connected |
| At least two edges | The cardinality of the edge subtype is at least two |
| The ordinary line graph | Mathlib SimpleGraph.lineGraph on the actual edge subtype |
| The Randić index | The sum over edgeFinset of the reciprocal square root of the product of the two endpoint degrees |
| Strict comparison | claim asserts the edge count divided by four is strictly less than the index. result proves its negation |

## Motivation

Ilić’s construction in Remark 3.4(a) yields the line graph of a multigraph. The question asks whether the quarter bound survives when the graph defining the line graph is simple. [Library note](../Library/TriangleFreeGraphs/ilic2026linegraphrandic.md)

## Gap

The pinned v1 explicitly poses the simple-graph question. Zhang and Wu give the corresponding bound for trees. Targeted arXiv and Crossref searches identified no settlement of the exact assertion. [Zhang–Wu](https://doi.org/10.3390/axioms11050210) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40060)

## Route

Start with $K_{k,n}$. Attach $3k$ length-two paths with fresh vertices to every vertex on the $n$-side. The graph is connected and simple and has $7kn$ edges. The three edge types give line-graph degrees $Q=n+4k-2$, $4k$, and $1$.

Each pair of distinct input edges shares at most one endpoint. The respective counts of line-graph edges from two core edges, a core and a first path edge, two first path edges, and the two successive edges of a path are
$k\binom{n}{2}+n\binom{k}{2}$, $3nk^2$, $n\binom{3k}{2}$, and $3nk$.
Consequently
\[
\frac{R(L(F))}{kn}
=\frac{n+k-2}{2Q}
+\frac32\sqrt{\frac{k}{Q}}
+\frac98-\frac{3}{8k}
+\frac{3}{2\sqrt{k}}.
\]
For $k\ge576$ and $n\ge576k$, the first term is strictly below $1/2$, the square-root terms are at most $1/16$ each, and the contribution $9/8-3/(8k)$ is below $9/8$. Their sum is strictly below $7/4$. Taking $k=576$ and $n=576^2$ gives $1{,}337{,}720{,}832$ input edges. The exact Lean statement is
```lean
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    letI := edges G
    G.Connected → 2 ≤ Fintype.card G.edgeSet →
      (Fintype.card G.edgeSet : ℝ) / 4 < randic G.lineGraph

theorem result : ¬ claim
```

## Falsifier

The exhibited graph would fail to refute the question if it fell outside the graph class or if its line-graph Randić index were strictly greater than one quarter of its input edge count. The proof checks the hypotheses on the same graph used for the strict bound.

## Evidence

The designated refutation theorem is the only public theorem and is exempt from four-slot registration under §3.9. The private family theorem proves the strict bound, connectedness, and the minimum edge count throughout the parameter range. The public theorem specializes the family to the closed graph. [Lean source](../D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.lean)

## Triage

### What the settlement shows

- **Proved.** The complete bipartite core gives the two shared-endpoint core counts without parallel input edges. The last edge of each attached path supplies a line-graph leaf. The exact weighting allows both types to coexist below the quarter bound. D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result
- **Known special case.** Zhang and Wu’s tree theorem gives $R(L(T))>|V(T)|/4>|E(T)|/4$ for trees with at least two edges. [Zhang–Wu](https://doi.org/10.3390/axioms11050210)
- **Open here.** The infimum of $R(G)/|V(G)|$ over connected claw-free graphs asked for in the first question of Problem 3.5 is undetermined by this argument.

## ASSUMED-UNVERIFIED

Targeted arXiv and Crossref searches found no prior settlement of the exact assertion. Full-text access to Liang–Wu was unavailable, and OpenAlex and Semantic Scholar returned rate-limit errors. Priority remains unverified.
