---
slug: guo-wu-2026-modular-edge-coloring-problem-5-2
bibkey: guowu2026modular
doi: 10.48550/arXiv.2608.10687
url: https://arxiv.org/abs/2608.10687v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.problem52_sharp_bipartite
---

# Guo–Wu Problem 5.2

## Problem

Guo and Wu ask in §5, p. 9 of arXiv:2608.10687v1.

> Problem 5.2. Is the bound in Lemma 3.1 sharp?

For $k\ge2$ and $1\le t<k$, Lemma 3.1 assumes a vertex partition $X\sqcup Y$ with sizes $2k-t$ and $2k$, and a set $A\subseteq X$ of size $t$. Vertices of $A$ have degree $2k$ and the rest have degree $k$. With $p_X=e(G[X])$, the bound is
\[
B(k,t,p_X)=k+\max\left\{0,\left\lceil\frac{t(k-t)-2p_X}{2k-t}\right\rceil\right\}.
\]
The partition may have internal edges on either side. [Lemma 3.1, pp. 4–5](https://arxiv.org/pdf/2608.10687v1#page=4) · [Problem 5.2, p. 9](https://arxiv.org/pdf/2608.10687v1#page=9)

## Motivation

The degree sums on the two parts are both $2k^2$. Each is the number of cross edges plus twice the corresponding internal edge count. Thus $e(G[X])=e(G[Y])$, and $p_X=0$ is equivalent to bipartiteness with the specified parts. At that value the ceiling in the bound is positive. [Lemma 3.1 and the observation following its proof](https://arxiv.org/pdf/2608.10687v1#page=4)

## Gap

For every admissible $k,t$ a connected graph attains $B(k,t,0)$. This gives an equality case in the general class for each pair, with $p_X$ chosen by the construction. The stronger quantification over every feasible $(k,t,p_X)$ is false, including for connected witnesses. At $(2,1,1)$ the degree and partition data are feasible and the bound is two. The odd-order obstruction excludes a two-coloring for every realization of those data.

## Route

GPT Pro supplied the cyclic multiplicity construction and the positive-$p_X$ example. Write $n=2k-t$, $r=\lfloor kt/n\rfloor$, $s=t-r$. The rows are $X$ and the $k+s$ columns are colors. The first $t$ columns are distinguished. For $t\ge2$, each high row takes $r$ consecutive distinguished columns cyclically, including its own, and adds $k$ copies in its own column. It also takes each of the $k-r$ remaining colors once. The low rows take $r$ consecutive distinguished columns starting at offsets $br$ and each remaining color once. The per-column cap is $2k$. The separate $t=1$ matrix gives the single high row a distinguished color with multiplicity $k+1$ and $k-1$ ordinary colors. Every low row uses all $k$ ordinary colors. [Construction attribution](https://github.com/the-omega-institute/trureturing/issues/45383)

Pad the matrix to common row and column sum $2k$, with a zero block where both indices are dummy. Hall's theorem and induction on the common sum give $2k$ perfect matchings. In each matching exactly $k$ pairs have two original indices. Each projected matching supplies one vertex of $Y$, and a pair gives a cross edge labeled by its column. The two projections are injective within a matching. This gives a simple graph and distinct incident colors on $Y$. Every high row appears in every projected matching. Together with positive degrees at the other rows this gives connectedness. The bipartite degree count supplies the lower inequality for every feasible palette.

## Falsifier

An admissible pair whose entire specified bipartite class requires strictly more than $B(k,t,0)$ would contradict the existence theorem. A modular coloring with fewer colors on the constructed graph would contradict its minimum claim.

## Evidence

`GuoWu52.problem52_sharp_bipartite` gives the connected graph and an `IsLeast` over natural palette sizes admitting modular colorings of its unordered edges. Its labeled vertex type has summands $A$, $X\setminus A$ and $Y$. It states the sizes, degree profile, specified bipartiteness and zero induced edge count of $X$.

At $(2,1,1)$, take $X=\{0,1,2\}$, $Y=\{3,4,5,6\}$, $A=\{0\}$ and edges $01,03,05,06,14,25,26,34$. In any hypothetical $k$-coloring under the degree hypotheses with odd $t$, one color has degree one at every vertex because at most $t<k$ colors can be heavy anywhere. Its edges would form a perfect matching on $4k-t$ vertices, an odd number. The obstruction applies to all feasible partitions with that odd $t$ whenever the bound equals $k$.

## Triage

The existential reading of Problem 5.2 has an affirmative answer for every admissible $k,t$. The feasible-triple reading fails. The attainment profile for other prescribed positive values of $p_X$, and the extremal coefficient in Problem 5.1, remain outside these conclusions.

## ASSUMED-UNVERIFIED

The screened arXiv history, citation index and adjacent results revealed no earlier all-$(k,t)$ equality theorem for these degrees and part sizes. The Pith source link was unavailable in the screen, so its displayed statements were used. Citation coverage and priority remain unverified. [Preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/45383)
