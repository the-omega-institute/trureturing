---
slug: celano-sieger-spiro-digraph-eulerian-involution
bibkey: celano2025eulerian
doi: 10.5070/C65165026
url: https://arxiv.org/abs/2309.07240v2
triage: theorem
motivation_gids:
  - D5/S1/Words/DavisWidthDescentDifferenceCoprime
---

# The descent-sign involution in Celano–Sieger–Spiro Problem 6.3

## Problem

Let $G=([n],E)$ be a simple bipartite graph and $D$ any orientation of
$G$, with one directed arc per edge. A labeling is a bijection
$\sigma\colon [n]\to[n]$. An arc $u\to v$ is a descent when
$\sigma(u)>\sigma(v)$. Write $\operatorname{des}_D(\sigma)$ for the number
of such arcs. The inverse labeling $\pi=\sigma^{-1}$ lists vertices in
increasing label order. It is an **even sequence** if for every $1\le j\le n$
the subgraph induced by $\{\pi(1),\ldots,\pi(j)\}$ has an even number of edges.
Problem 6.3 asks for an explicit involution $\phi$ on labelings whose fixed
points are exactly the inverses of even sequences and for which
$(-1)^{\operatorname{des}_D(\phi(\sigma))}=-(-1)^{\operatorname{des}_D(\sigma)}$
whenever $\phi(\sigma)\ne\sigma$.
[Definition 1.3](https://arxiv.org/pdf/2309.07240v2#page=3) ·
[Problem 6.3, preprint pp. 33–34](https://arxiv.org/pdf/2309.07240v2#page=33) ·
[Journal article, p. 34](https://doi.org/10.5070/C65165026)

## Motivation

On the directed path $1\to2\to\cdots\to n$, the source descent statistic is
the ordinary adjacent descent statistic. The frozen Davis module uses the
same comparison in `widthDescents 1` and sums its monomials in `eulerian`,
with labels shifted from $[n]$ to `Fin n`. The source's Proposition 3.1
identifies the inverses of even sequences on an undirected path with
alternating permutations.
[Frozen Davis module](../D5/S1/Words/DavisWidthDescentDifferenceCoprime.lean) ·
[Source note](../Library/PermutationPatterns/celano2025eulerian.md) ·
[Source §§1 and 3.1](https://arxiv.org/abs/2309.07240v2)

## Gap

Write $A_D(t)=\sum_{\sigma}t^{\operatorname{des}_D(\sigma)}$,
$\nu(G)=|A_D(-1)|$, and let $\eta(G)$ count even sequences. The published
Theorem 1.4 already establishes $\nu(G)=\eta(G)$ for bipartite graphs,
complete multipartite graphs and blowups of cycles. For bipartite graphs,
its proof uses the deletion recurrence through Lemma 3.7 and Corollary 3.11.
Problem 6.3 asks for the explicit pairing of labelings for each bipartite
orientation. The paper cites Stanley's tree involution for paths.
[Theorem 1.4](https://arxiv.org/pdf/2309.07240v2#page=4) ·
[Published paper](https://doi.org/10.5070/C65165026) ·
[Stanley, vol. 1, 2nd ed., Exercise 135(b) and solution](https://math.mit.edu/~rstan/ec/ec1.pdf)

## Route

The construction works on every finite simple graph with any orientation.
For $\pi=\sigma^{-1}$ and $0\le j\le n$, let $S_j=\{\pi(1),\ldots,\pi(j)\}$
and $e_j=|E(G[S_j])|$. Set $k=\max(\{0\}\cup\{j\mid 1\le j\le n,\ e_j\text{ is odd}\})$.
Define $r_k$ on $[n]$ by
$$
r_k(i)=\begin{cases} k+1-i & i\le k,\\ i & i>k. \end{cases}
\qquad
\phi(\sigma)=r_k\circ\sigma.
$$
Thus $\phi(\sigma)^{-1}=\pi\circ r_k$ reverses the first $k$ vertices of
the inverse labeling and keeps the suffix in place. When $k=0$, every
prefix is even and $\phi$ fixes $\sigma$, including the empty order.

If $k>0$, then every prefix of length $j\ge k$ retains its vertex set
under the reversal, because it contains the whole reversed segment and
the same suffix through position $j$. Its edge count is unchanged. In
particular the length-$k$ count stays odd and every later count stays even.
The second application therefore selects the same $k$, and $r_k^2$ is
the identity. The empty prefix and any one-vertex prefix have no edges,
so a positive selected $k$ is at least two. The vertex with label $1$ then
moves to label $k$, so every such labeling belongs to a two-cycle. This proves
the fixed-point criterion as well as involutivity.

An arc descends exactly when its tail occurs later than its head in
$\pi$. For an arc with both endpoints in $S_k$, their relative order
reverses and its descent indicator toggles. If both endpoints are outside
$S_k$, their ranks stay fixed. If exactly one is inside, it precedes the
outside endpoint before and after reflection. Thus exactly the $e_k$
internal arcs toggle. If $b$ of them were descents before reflection,
$$
\operatorname{des}_D(\phi(\sigma))-\operatorname{des}_D(\sigma)=e_k-2b
$$
as an integer. This is odd, so the weights cancel on every two-cycle for
every orientation. [Public proof for #37070](https://github.com/the-omega-institute/trureturing/issues/37070#issuecomment-7299292234)

When $|E(G)|$ is odd, every labeling selects $k=n$. Even-Zohar's
§4.2, Lemma 10(2), already gives this full-prefix branch by whole-order
reversal. His normalized average sign is $A_D(-1)/n!$, since each factor
$\operatorname{sgn}(\sigma(v)-\sigma(u))$ is negative exactly for a descent
on $u\to v$. The rank complement for this branch is
$\sigma(v)\mapsto n+1-\sigma(v)$. Celano, Sieger and Spiro also use rank
complement in Proposition 2.1(a) and odd-edge cancellation in Lemma 3.4.
[Even-Zohar, average sign](https://arxiv.org/pdf/1511.09469v3#page=11) ·
[Even-Zohar, §4.2, Lemma 10(2)](https://arxiv.org/pdf/1511.09469v3#page=14) ·
[Published Even-Zohar article](https://doi.org/10.1002/rsa.20704) ·
[Celano–Sieger–Spiro](https://doi.org/10.5070/C65165026)

The cancellation leaves the signed sum over the inverses of even sequences
for any simple graph. In the bipartite orientation with all arcs directed
from $U$ to $W$, the number of descents of a fixed labeling is the sum,
over vertices of $U$, of their numbers of earlier neighbors. Each such
number is $e_j-e_{j-1}$ at the vertex's position $j$ and is even. Hence
every fixed weight is $+1$ in this orientation. Reversing $q$ arcs
multiplies every weight by $(-1)^q$, giving $|A_D(-1)|=\eta(G)$ for every
bipartite orientation. In general the fixed weights can mix. The graph with
edges $12,13,14,23$, oriented from smaller to larger vertex, has fixed
orders $(2,4,1,3)$ and $(3,4,1,2)$ with prefix counts $(0,0,2,4)$ and
descent counts $2$ and $3$, respectively.

## Falsifier

A finite simple orientation and labeling would refute the construction
if applying the rule twice changed the labeling, if the fixed-point test
disagreed with evenness of the inverse sequence, or if a moved labeling
and its image had the same descent parity.

## Evidence

The Lean theorem `problem_6_3` proves all three clauses for the named
function `lastOddPrefixReversal` on vertex-to-label equivalences. In the
formalization, `Fin n` uses zero-based ranks, so the reversed ranks are
exactly those with value less than $k$. The absence of loops and opposite
arcs ensures that `inducedEdges_card` counts one arc per induced edge.
A scoped Lean check applied the theorem with the source's vertex set and
read the axiom closure `{propext, Classical.choice, Quot.sound}`. The
signed-sum and bipartite fixed-sign conclusions above have the given
prose proofs. [Lean source](../D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lean) ·
[Issue #37070](https://github.com/the-omega-institute/trureturing/issues/37070)

An independent finite audit checked every labeled simple graph, every
orientation and every labeling for $0\le n\le5$, covering 1,100 graphs
and 7,103,546 oriented labelings. The universal conclusion follows from
the proof and the scoped Lean check.

## Triage

Theorem. The explicit construction answers Problem 6.3 for every
finite simple orientation. Conjecture 6.2 concerns an Eulerian deletion
recurrence, and Conjecture 6.4 concerns root multiplicity at $-1$.
[Source §6](https://arxiv.org/pdf/2309.07240v2#page=33)

## ASSUMED-UNVERIFIED

The bounded priority review found no earlier statement of the general
last-odd-induced-prefix rule, including its equivalent recursive form
that leaves the last vertex fixed while the remaining prefix has even edge
count. It examined the source article, the cited path construction, earlier
graphical sign and major-index literature, and returned index records.
The MathDB queries returned at most 50 hits each and the two same-source
records concern Conjectures 6.2 and 6.4. Some citation and web endpoints
were rate-limited or inaccessible, and some older papers remained unread.
Priority beyond the examined sources remains unverified.
[MathDB 359926](https://mathdb.com/p/359926) ·
[MathDB 359927](https://mathdb.com/p/359927) ·
[Issue #37070](https://github.com/the-omega-institute/trureturing/issues/37070)
