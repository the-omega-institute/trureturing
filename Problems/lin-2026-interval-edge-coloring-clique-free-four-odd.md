---
slug: lin-2026-interval-edge-coloring-clique-free-four-odd
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_cut_profile
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.prependK4
---

# Lin’s clique-restricted maximum span at odd order

## Problem

In §11, Yu-Chia Lin asks about “determining the remaining non-divisible cases of $M_r(n)$.” This dossier fixes $r=4$ and asks for the exact value of $M_4(n)$ at every odd order $n\ge3$. [Lin v1, §11, printed p. 31](https://arxiv.org/html/2612.05310v1#S11) · [Library note](../Library/EdgeLabeling/lin2026takagi.md) · [#43605](https://github.com/the-omega-institute/trureturing/issues/43605)

Here $M_4(n)$ maximizes the span over interval edge colorings of finite simple graphs on exactly $n$ vertices with at least one edge and no five pairwise adjacent vertices. The clique condition is equivalent to clique number at most four. A span $w$ is a natural number and counts the colors in the full palette $1,\ldots,w$. Edges sharing a vertex have distinct colors, and at each nonisolated vertex $v$ the incident colors form a consecutive interval of length $d(v)$, the number of neighbors of $v$. The degree can vary from vertex to vertex. Isolates have empty palettes, count toward $n$, and are allowed alongside disconnected graphs. [Lin v1, §§1–2 and §10](https://arxiv.org/pdf/2612.05310v1)

## Motivation

At odd order $4\nmid 2n$, so the equality clause of Theorem 10.2 does not apply. This is one restricted family within the published question. Its exact value tests whether the rounded Turán upper bound is attainable throughout that parity class. [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

## Gap

For $r=4$, Theorem 10.2 gives the upper bound $\lfloor 3n/2-2+1/(2n)\rfloor=(3n-5)/2$ at odd $n\ge3$. Its equality clause gives $M_4(n)=3n/2-2$ at even $n\ge2$. The missing assertion is an attaining coloring for every odd $n\ge3$. [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

## Route

At the even event cut indexed by $x$, let $S_x$ have $2b$ active vertices. Moving to the cut at color coordinate $y$ changes at most $2|x-y|$ active vertices. The matching at $y$ has $|S_y|/2$ edges, and every edge with an endpoint outside $S_x$ uses a distinct vertex of $S_y\setminus S_x$. Hence at least $(|S_x|-|S_x\triangle S_y|)/2$ matching edges lie inside $S_x$, giving the weight $(b-|x-y|)_+$. Summing over the disjoint color classes bounds the triangular weight sum $T_x(b)$ by the number $e_x$ of edges induced on $S_x$. Turán’s bound for that $K_5$-free induced graph gives $2T_x(b)\le2e_x\le3b^2$. [Lin v1, §§2–3 and §10](https://arxiv.org/pdf/2612.05310v1)

Compare the normalized potential $4nU(x)$ with $nx(n-x)$. Their difference $Z$ has zero boundary values and nonnegative second differences in the convention $2Z(x)-Z(x-s)-Z(x+s)$ at the chosen step $s$. Use $s=b$ when $b>0$, and $s=1$ at a zero-width cut where no color occurs and $T_x(1)=0$. The least-minimizer argument gives $Z\ge0$. At $x=1$ and $x=n-1$ the step is one, and integrality sharpens $2T_x(1)\le3$ to $T_x(1)\le1$. The second difference there is at least $2n$, so each of these two cuts has $Z\ge n$. The endpoint identity yields $2w\le3n-4$ for orders $n\ge3$. At odd $n$ this gives $w\le(3n-5)/2$.

For $n=2g+1$ with $g\ge1$, take $g$ consecutive pairs indexed from zero. The edge of pair $i$ has color $3i+1$. The four edges to pair $i+1$ split into two perfect matchings of colors $3i+2$ and $3i+3$. Add a leaf to an endpoint of the last pair with color $3g-1$. The incident blocks abut at every vertex, and every color from $1$ to $3g-1$ occurs. A clique lies in two consecutive pairs, in a single pair, or in the pendant edge. The Lean construction starts with the two-edge path of span two and uses `Coloring.prependK4` on a color-one edge to add two vertices and three colors. The old graph is induced, and a clique containing a fresh vertex lies within the four vertices of the attachment. [Lin v1, §8 and Corollary 10.4](https://arxiv.org/pdf/2612.05310v1)

## Falsifier

At any odd $n\ge3$, a $K_5$-free interval coloring with span greater than $(3n-5)/2$ would contradict the upper bound. The attaining family requires an edge of each color and proper, consecutive incident palettes. A missing color, a gap or a collision in an incident palette, or a five-clique in that family would invalidate the proposed witness.

## Evidence

The compiled `Finish.lean` probe establishes this exact theorem. The intended owner is `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd`.

```lean
theorem IntervalColoring.isGreatest_cliqueFree_of_odd {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) :
    IsGreatest {w | ∃ G : IntervalColoring.Coloring n w, G.toSimpleGraph.CliqueFree 5}
      ((3 * n - 5) / 2)
```

`Coloring n w` uses the vertex type `Fin n` and a finite set of increasing endpoint pairs. `toSimpleGraph` turns those pairs into unordered adjacency, and `CliqueFree 5` excludes a clique on five distinct vertices. The Lean carrier permits span zero for the edge-empty graph. The attaining span is at least two, so allowing zero leaves the greatest value equal to Lin’s maximum over graphs with an edge. `IsGreatest` asserts both attainment and the bound on every attainable natural span. Natural-number division is exact here because $n$ is odd.

## Triage

### What the settlement shows

The exact value $M_4(n)=(3n-5)/2$ holds for every odd $n\ge3$. The endpoint correction makes the Turán comparison sharp at those orders, and the path with successive four-clique attachments realizes equality. The result fills the odd-order case for $r=4$ alongside Theorem 10.2’s even-order case. The other clique parameters in §11 are outside this dossier’s scope. [Lin v1, Theorem 10.2 and §11](https://arxiv.org/pdf/2612.05310v1)

## ASSUMED-UNVERIFIED

Historical priority for the exact odd-order formula is unverified. Lin v1 already supplies the upper bound and both ingredients of the attaining construction, the pair chain and the pendant extension. The attribution supported here is a restricted corollary of Lin v1. [Lin v1, §8, Theorem 10.2 and Corollary 10.4](https://arxiv.org/pdf/2612.05310v1)
