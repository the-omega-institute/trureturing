---
slug: lin-2026-interval-edge-coloring-clique-free-six-order-three
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_actual_even_cut_profile
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_endpoints
---

# Lin’s clique-restricted maximum span at multiples of three

## Problem

In §11, Yu-Chia Lin asks about “determining the remaining non-divisible cases of $M_r(n)$.” The case here is $r=6$ and $n=3g$ for odd integers $g\ge1$. The theorem gives $M_6(3g)=5g-3$ for every integer $g\ge1$. [Lin v1, §11, printed p. 31](https://arxiv.org/html/2612.05310v1#S11) · [Library note](../Library/EdgeLabeling/lin2026takagi.md) · [Preregistration #43622](https://github.com/the-omega-institute/trureturing/issues/43622)

The maximum $M_6(n)$ ranges over interval edge colorings of finite simple graphs on exactly $n$ vertices with at least one edge and with no clique on seven vertices. In a coloring of span $w$, every color from $1$ to $w$ occurs. Edges sharing a vertex have distinct colors, and each nonisolated vertex has a consecutive incident palette. Isolates count toward the order, and disconnected graphs are allowed. [Lin v1, §§1–2 and §10](https://arxiv.org/pdf/2612.05310v1)

## Motivation

At every order $3g$, the divisor condition $6\mid 2n$ holds. At odd $g$, the order is odd, so the even-order equality clause in Theorem 10.2 leaves attainment unresolved as a family. [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

## Gap

Theorem 10.2 gives the upper bound $5g-3$ for all $g\ge1$. In its comparison formula, the Takagi value at $1/6$ is $1/2$ and the periodic correction $h(g/2)$ vanishes at the integers and half-integers. Its equality clause supplies attainment for every even $g\ge2$. The missing part is uniform attainment for odd $g$. [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

## Route

### Upper bound

At an even event cut $x$ let $S_x$ have $2b$ active vertices and let $c_t$ be the coordinate of color $t$. The matching at $c_t$ has $|S_{c_t}|/2$ edges. Each matching edge that leaves $S_x$ uses a distinct vertex in $S_{c_t}\setminus S_x$. The active sets differ in at most $2|x-c_t|$ vertices, so at least $\max(b-|x-c_t|,0)$ edges of color $t$ lie wholly in $S_x$. Summing over disjoint color classes bounds the triangular weight sum $T_x(b)$ by the number of induced edges. Turán’s bound gives $3T_x(b)\le5b^2$. Write $\rho(z)=\mathbf{1}_{3\nmid z}$. Since $5b^2$ has remainder $2$ modulo three when $3\nmid b$, integrality sharpens the inequality to $3T_x(b)+2\rho(b)\le5b^2$. [Lin v1, §§2–3 and §10](https://arxiv.org/pdf/2612.05310v1)

Use $\Delta_b f(x)=2f(x)-f(x-b)-f(x+b)$ and let $Q$ be the cut potential normalized by $6n$. At a positive-width cut, $\Delta_b Q(x)=6n(2b^2-T_x(b))\ge 2nb^2+4n\rho(b)$. For $V(x)=nx(n-x)+4n\rho(x)$, the quadratic contributes $2nb^2$ and $\Delta_b\rho(x)\le\rho(b)$. When $3\mid b$ the three residues agree. Otherwise the two shifted positions cannot both be multiples of three. Thus $\Delta_b(Q-V)(x)\ge0$. At an empty interior cut no color has coordinate $x$, so step one has zero triangular weight and gives the same comparison. Both $Q$ and $V$ vanish at $0$ and $n$. If the global minimum of $Q-V$ on the cuts $0,\ldots,n$ were negative, its smallest minimizer would lie in the interior. At the chosen step, the left neighbor would have a strictly larger value and the right neighbor would have at least the minimum value, contradicting the second-difference inequality.

At each of $1$ and $n-1$, $V$ equals $n(n+3)$. The potential’s endpoint identity gives $2n(n+3)\le Q(1)+Q(n-1)=6n(2n-2-w)$. Dividing by $2n$ yields $3w+9\le5n$, so $w\le5g-3$.

### Attainment

At $g=1$ the two-edge path uses colors $1$ and $2$. For $g\ge2$ put $m=g-2$. Use the following edge rows with local vertex labels. The color of row $r$ is $1+r$ in the initial block, $4+5i+r$ in repeat block $0\le i<m$, and $4+5m+r$ in the terminal block. Add $1+3i$ to both labels in repeat block $i$ and $1+3m$ in the terminal block.

| Row $r$ | Initial block | Repeat block | Terminal block |
| --- | --- | --- | --- |
| 0 | $(0,1)$ | $(0,3), (1,2)$ | $(0,3), (1,2)$ |
| 1 | $(0,3), (1,2)$ | $(0,5), (1,4), (2,3)$ | $(1,4), (2,3)$ |
| 2 | $(0,2), (1,3)$ | $(0,4), (1,3), (2,5)$ | $(1,3), (2,4)$ |
| 3 | | $(1,6), (2,4), (3,5)$ | $(3,4)$ |
| 4 | | $(1,5), (2,6), (3,4)$ | |

The first shared boundary is vertices $1,2,3,4$, with vertex $4$ initially unused. In local slots $0,1,2,3$ the old boundary edges are precisely $(0,1)$ and $(0,2)$. The repeat and terminal rows avoid these pairs, and each repeat leaves the same two-edge pattern on its new boundary, slots $3,4,5,6$. Each used vertex of the initial boundary reaches the last initial color. In the subsequent blocks every incoming boundary vertex starts at row zero and appears consecutively through its last row. The fresh slots also have consecutive row sets, and the four outgoing repeat slots all reach row four. Thus adjoining blocks preserves consecutive palettes. The nonempty rows are matchings, so the coloring is proper and uses every color from $1$ through $5m+7=5g-3$ on the $3m+6=3g$ vertices.

Every row contains at most three edges, so at most six vertices have any given color. In a clique, any two vertex palettes intersect at their edge color. The largest of their starting colors therefore lies in every palette. Seven clique vertices would all have that color, contradicting the bound of six.

## Falsifier

A valid $K_7$-free interval coloring of span greater than $5g-3$ at any order $3g$ with $g\ge1$ would contradict the upper bound. A repeated edge, a row that fails to be a nonempty matching, a gap in a vertex palette, or a seven-clique would invalidate the attaining schedule.

## Evidence

The Lean theorem in `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree` combines the cut comparison for the upper bound with the three-vertex coloring and symbolic schedule for attainment.

```lean
theorem IntervalColoring.isGreatest_cliqueFree_seven_of_three_mul {g : ℕ} (hg : 1 ≤ g) :
    IsGreatest {w | ∃ G : Coloring (3 * g) w, G.toSimpleGraph.CliqueFree 7} (5 * g - 3)
```

Here `Coloring` means `IntervalColoring.Coloring`, with vertex type `Fin (3 * g)` and increasing endpoint pairs interpreted as unordered adjacency by `toSimpleGraph`. `IsGreatest` asserts both the existence of a coloring at the stated span and the upper bound over all attainable natural spans. The Lean carrier also includes span zero for the edge-empty graph. Since $5g-3\ge2$, the attaining coloring has an edge and the maximum is exactly Lin’s $M_6(3g)$.

## Triage

The modulo-three correction recovers the published upper bound in integer arithmetic. The matching schedule makes that bound sharp throughout the family and in particular supplies the odd-$g$ attainment left by Theorem 10.2. [Lin v1, Theorem 10.2 and §11](https://arxiv.org/pdf/2612.05310v1)

## ASSUMED-UNVERIFIED

Historical priority for the odd-$g$ family remains unverified. The preregistration records a single arXiv version, zero citing works in OpenAlex, and no matching result in its GitHub and local dossier searches. [Preregistration #43622](https://github.com/the-omega-institute/trureturing/issues/43622) · [OpenAlex](https://openalex.org/W7242542490)
