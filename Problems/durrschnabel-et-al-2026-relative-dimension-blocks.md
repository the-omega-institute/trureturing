---
slug: durrschnabel-et-al-2026-relative-dimension-blocks
bibkey: durrschnabel2026relative
doi: 10.48550/arXiv.2609.05166
url: https://arxiv.org/html/2609.05166v1#S4.p8.1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower
---

# Relative dimension of posets with bounded block relative dimension

## Problem

Dominik Dürrschnabel, Jędrzej Hodor, Piotr Micek, Gerd Stumme and William T.
Trotter pose Question 4 in §4 of *Relative Dimension of Posets*,
arXiv:2609.05166v1.

> Is there a function $f$ such that for every poset $P$, if all its blocks
> have relative dimension at most $d$, then the relative dimension of $P$
> is at most $f(d)$?

The paper works with finite posets. The paragraph introducing the question
assumes a connected cover graph and calls the induced subposet on a maximal
2-connected vertex set a block.
[Question 4 and its setup](https://arxiv.org/html/2609.05166v1#S4.p7)

## Motivation

A partial linear extension is a linear extension of an induced subposet.
A local realizer $\mathcal L$ is a set of such orders that jointly covers each
pair, including $x=x$, and witnesses each of the two orientations of every
incomparable pair. The poset prescribes the orientation whenever two
comparable vertices occur together. For nonempty $P$, the relative dimension
$\operatorname{rdim}(P)$ is the minimum of
$\sum_{L\in\mathcal L}|\operatorname{dom}(L)|/|P|$. It is $0$ on the empty
poset. A full realizer yields $\operatorname{rdim}(P)\le\dim(P)$, where
$\dim$ is ordinary order dimension.
[Local realizers](https://arxiv.org/html/2609.05166v1#S1.SS3) ·
[Relative dimension](https://arxiv.org/html/2609.05166v1#S1.SS4)

The frozen word-order result below illustrates the reversal-counting method
for ordinary realizers. In Question 4, an order may omit vertices, so the
relevant lower bound counts reversals per unit of occurrence cost.
[Word-order reversal counting](../Blueprint/D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower.md)

## Gap

The source paper gives unbounded relative dimension for height-two posets
and shows how a disjoint chain can lower the average. A counterexample to
Question 4 must keep the padded part in a single 2-connected block and
retain a large average for the whole connected poset. Restriction gives a
lower bound on the cost contributed by the restricted vertices, with the
denominator still to be accounted for.
[Theorem 3](https://arxiv.org/html/2609.05166v1#Thmtheorem3) ·
[Padding example in §1.4](https://arxiv.org/html/2609.05166v1#S1.SS4)

## Route

For every real $d>2$ and every real $M$, each construction below gives a
finite nonempty poset $P$ with connected cover graph, with
$\operatorname{rdim}(B)<d$ for every block $B$ and
$\operatorname{rdim}(P)>M$. At $d=2$ there is a uniform bound of $8$.

For a nonempty induced subposet $S$ of $P$, restrict every member of a
local realizer $\mathcal L$ to $S$. Removing empty and duplicate orders
preserves every required witness, so

$$
|S|\operatorname{rdim}(S)
\le \sum_{L\in\mathcal L}|\operatorname{dom}(L)\cap S|.
$$

### Binary dot products and pendant leaves

Fix $k\ge1$, set $t=2^k$ and $n=t^2$, and let $Q$ have disjoint lower and
upper copies of $V=\mathbb F_2^{2k}$. The only strict comparisons are
$a<b$ between a lower $a$ and an upper $b$ with $a\cdot b=1$. Write
$q=2n=|Q|$.

If all dot products in $X\times Y$ are zero, the span of $Y$ lies in the
orthogonal complement of the span of $X$. The coordinate pairing is
nondegenerate, since any nonzero vector pairs to $1$ with a coordinate
vector. The two spans thus have dimensions summing to at most $2k$, so
$|X||Y|\le t^2$.

If a partial linear extension $L$ puts an upper $b$ before a lower $a$,
the upper prefix ending at $b$ and lower suffix starting at $a$ form a
zero-dot-product rectangle. Every upper vertex in the prefix precedes
every lower vertex in the suffix. The two sets cannot both have size at
least $t+1$. Each reversed cross pair therefore uses one of the first $t$ upper
vertices or one of the last $t$ lower vertices of $L$. This accounts for
at most $t|L|$ reversals. There are $Z=n(n+1)/2$ zero pairs, since a
nonzero lower vector is orthogonal to $n/2$ of the upper vectors and the
zero vector to all $n$. Each zero pair must be reversed at least once, so

$$
\operatorname{rdim}(Q)\ge \frac{Z}{tq}
=\frac{n+1}{4t}\ge\frac{t}{4}.
$$

Put an antichain $C$ of size $m=4\binom q2$ in parallel with $Q$, meaning
there are no comparisons between the two parts. Adjoin a common least
vertex $0_B$ and greatest vertex $1_B$ to form $B$ of size $N=q+m+2$.
Two full extensions, with $Q$ before $C$ in one and $C$ before $Q$ in the
other and with opposite orders on $C$, jointly cover every pair and give
both orientations of each incomparable pair involving $C$. Include
the permitted two-element orders on each distinct pair inside $Q$,
at total additional cost at most $4\binom q2$. Thus
$\operatorname{rdim}(B)\le 2+m/N<3$. For a general $d>2$, use an integer
$m\ge2$ with $m>4\binom q2/(d-2)$ and the same additional-cost bound.

Deleting an extreme leaves every vertex connected to the other by a
saturated chain. After deleting an interior vertex, a surviving member of
$C$ joins the two extremes by cover edges. Each other interior vertex
has a cover edge to at least one extreme because the interior has height
at most two. Hence the cover graph of $B$ is 2-connected.

Attach $W=N$ distinct leaves immediately below each lower vertex of $Q$
and above each upper vertex of $Q$. Generate $P$ from these relations and
the order on $B$. The leaves are extremal and each has just one cover
neighbor. They preserve all old covers and their edges are bridges.
Thus $B$ is the only block with at least three vertices. A bridge,
if included, induces a two-element chain of relative dimension $1$.

Selecting one leaf from each group induces $Q$. A selected lower leaf
lies below a selected upper leaf exactly when their attachment points
are comparable in $Q$, and leaves on the same side are incomparable.
In any local realizer choose a leaf of minimum occurrence count from
each group. The selected leaves contribute at least
$q\operatorname{rdim}(Q)$ occurrences by restriction, and at most $1/W$
times the total occurrence count of all leaves by averaging within
groups. Since $|P|=N+Wq=W(q+1)$,

$$
\operatorname{rdim}(P)\ge
\frac{q}{q+1}\operatorname{rdim}(Q)\ge \frac{2^k}{8}.
$$

Choose $k$ so that $2^k/8>M$.

### Affine incidences and pendant chains

For a prime $p$, let the lower side of $Q$ consist of points $(x,y)$ of
$\mathbb F_p^2$ and the upper side consist of nonvertical lines $(s,t)$
representing $y=sx+t$. Use disjoint carriers and declare a point below
a line exactly when the point is off the line. There are $q=2p^2$
vertices. Each point and slope give a unique incident line, hence $p^3$
incomparable cross pairs. Two distinct points share at most one
nonvertical line. Equal first coordinates rule out a common line, and
unequal first coordinates determine the slope and intercept uniquely.

In an order $L$ meeting both sides let $b_0$ be its earliest line and
$a_0$ its latest point. A reversal $b<_L a$ with $b\ne b_0$ and $a\ne a_0$
would give $b_0<_L b<_L a<_L a_0$. Both lines must then contain both
points, since every upper-before-lower pair must be incomparable.
Charge each reversal involving $b_0$ to its point, and every remaining
reversal to its line, which must precede $a_0$. The charges are injective
into the domain of $L$. Orders meeting one side have zero reversals.
Covering all $p^3$ reversals therefore costs at least $p^3$ in any local
realizer, giving $\operatorname{rdim}(Q)\ge p/2$.

Put a chain $C$ of $m\ge1$ vertices in parallel with $Q$ and adjoin common
extremes $0_B,1_B$. Set $N=q+m+2$ and
$I=2\binom{p^2}{2}+p^3$, the number of unordered incomparable pairs of
$Q$. Fix an order extending $Q$. Take the full extension $0_B,Q,C,1_B$
and the partial extension $C,Q$ on the interior, with the same
internal orders. The full extension covers each pair and the two
extensions witness both orientations across $Q$ and $C$. For each
incomparable pair inside $Q$, add its opposite two-element order.
The relative dimension of $B$ is at most

$$
\frac{N+(N-2)+2I}{N}=2+\frac{2I-2}{N}<d
$$

when $m>2I/(d-2)$.

Deleting an extreme leaves saturated paths to the survivor. Deleting a
$Q$ vertex leaves the entire chain between the extremes, and every
remaining $Q$ vertex has a cover edge to at least one extreme. Deleting
a $C$ vertex leaves a saturated path through the nonempty $Q$ between
the extremes, and each surviving chain segment attaches to an extreme.
Thus the cover graph of $B$ is 2-connected.

Attach a chain of $w$ new vertices below each point and above each line.
Define $P$ by reachability in the upward orientation of the old cover
edges and the attached paths. A directed cycle cannot use a pendant path,
and a directed path between old vertices stays inside $B$. The old
comparisons and covers persist. Every attached edge is a bridge and
hence a cover, since there is no alternative path between its endpoints.
Any cover of the reachability order must be a generating edge. Thus
$P$ is connected, with $B$ its only block of size at least three and
relative dimension $1$ on any bridge block.

For $1\le j\le w$, let $S_j$ contain the rank-$j$ vertex from each
attached chain, with ranks increasing along the order. A comparison
between distinct chains must ascend from a point chain through its
attachment point to the attachment line of a line chain and then to the
target. Every old point-to-line comparison supplies such a path, so
$S_j$ induces $Q$. The $S_j$ are pairwise disjoint. Summing the restriction
bound over them and setting $w=N$ yields

$$
\operatorname{rdim}(P)\ge
\frac{wq\operatorname{rdim}(Q)}{N+wq}
=\frac{q}{q+1}\operatorname{rdim}(Q)
\ge\frac{qp}{2(q+1)}>\frac p4.
$$

A prime $p>\max(2,4M)$ suffices. At $d=3$, one concrete choice is $p=7$
and $m=5390$. Then $q=98$, $I=2695$, $N=5490$ and $|P|=543510$.
The direct block estimate is $2+5388/5490<3$, and the global estimate
is $\operatorname{rdim}(P)\ge343/99>3$.

### The endpoint $d=2$

A maximal 2-connected vertex set in a cover graph is order-convex.
If a saturated chain between its vertices leaves and re-enters the
set, the excursion has distinct endpoints in the block and interior
outside it. Adding that path preserves 2-connectivity. After deleting
an old vertex the old remainder is connected and every surviving segment
attaches to it. After deleting an internal path vertex both surviving
segments attach to the old block. This contradicts maximality. Every
vertex between two block vertices lies on a saturated chain between
them. The induced subposet therefore has exactly the cover graph of
the block. A bridge's two endpoints also form a convex set.

In a block $B$ on $N\ge3$ vertices, say a vertex is universal if it is
comparable to every vertex of $B$. A universal vertex with vertices
both below and above it would disconnect the cover graph upon deletion.
No cover can go directly from a vertex below it to a vertex above it.
Thus only the least and greatest vertices can be universal, with their
number $u\le2$. If $\operatorname{rdim}(B)\le2$, take a local realizer
of cost at most $2N$. Each vertex occurs at least once, and each
nonuniversal vertex at least twice, as it needs both orientations
with an incomparable partner. The minimum contributions total
$2N-u$, so at most $u$ vertices occur more than twice.

Delete the vertices occurring more than twice. On every remaining
incomparability edge the endpoints must occur in the same two witness
orders. This pair of orders propagates throughout each component of
the remaining incomparability graph and restricts to a realizer of
the component. A singleton component uses its unique order. Every
vertex outside a component is comparable to all its vertices and
lies on the same side of the ends of each incomparability edge by
transitivity. Propagating along paths in both components shows that
distinct components are uniformly ordered. Concatenate the component
orders in that order to obtain at most two full extensions realizing
the remainder.

Extend these orders to $B$. Prescribing the order on the remaining
vertices preserves acyclicity, since a purported cycle using added
comparisons would compress to a cycle in their prescribed order.
For each deleted vertex $x$, add two full extensions. In one, place
its strict downset first, then $x$, then the rest. In the other,
place the complement of its principal upset first, then $x$, then
its strict upset. The prefixes are ideals, so both extensions can
be formed, and together they witness both orientations with every
incomparable partner of $x$. Hence $\dim(B)\le2+2u\le6$.

A bridge block has dimension $1$, and a singleton poset has dimension
$1$. Trotter, Walczak and Wang's block theorem now gives
$\operatorname{rdim}(P)\le\dim(P)\le6+2=8$ for connected $P$.
[Dimension and cut vertices, Theorem 1](https://arxiv.org/html/1505.08162v4#Thmtheorem1)

## Falsifier

Set $d=3$. Given any finite candidate value $f(3)$, set $M=f(3)$ in
either construction. The resulting connected poset has relative
dimension greater than $f(3)$ while every block has relative dimension
less than $3$. The same examples refute the formulation quantified
over all finite posets.

## Evidence

The binary dot-product and leaf construction is the earlier local
proof. The affine-incidence and chain construction is a follow-up and
also supplies the $d=2$ argument. They prove the same negative answer
using different reversal bounds, padding orders and occurrence counts.
The public preregistration records the test at $d=3$ and discloses that
both constructions preceded it.
[Preregistration under #37201](https://github.com/the-omega-institute/trureturing/issues/37201#issuecomment-7302016676) ·
[Literature and attribution](../Library/FiniteGeometry/durrschnabel2026relative.md)

The constructions and endpoint are mathematical proofs. Scoped Lean
checks cover the rectangle cutoff, affine incidence identity and
count, the reversal bound's endpoint and counting steps, the rational
padding and denominator inequalities, and the numerical example.

## Triage

Theorem. The largest real block bound that admits a finite uniform
global bound in the connected setting is $2$.

## ASSUMED-UNVERIFIED

The optimal uniform bound at $d=2$ and public priority remain
unverified. A full Lean formalization of the block decomposition,
counterexample families and endpoint theorem remains outside the
scoped checks.
