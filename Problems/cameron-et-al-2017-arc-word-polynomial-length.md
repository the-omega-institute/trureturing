---
slug: cameron-et-al-2017-arc-word-polynomial-length
bibkey: cameron2017arcsemigroups
doi: 10.1007/s10801-016-0703-9
url: https://arxiv.org/abs/1602.00935v1
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/DagCompletion/StrongComponentQuotient
---

# Polynomial word length in arc-generated semigroups

## Problem

Cameron, Castillo-Ramirez, Gadouleau and Mitchell ask in §3, Problem 1 of
arXiv:1602.00935v1 and §4, Conjecture 4.3 of the journal article whether
$\ell_{\max}(n)$ is upper bounded by a polynomial in $n$. For a simple
digraph $D$ on $[n]=\{1,\ldots,n\}$, $n\ge2$, the generator $e_{uv}$ for an
arc $u\to v$ sends $u$ to $v$ and fixes all other vertices. Words act from
left to right. The semigroup $\langle D\rangle$ consists of transformations
represented by nonempty words. The minimum length $\ell(D,\alpha)$ is
taken over words giving the full transformation $\alpha$. The source
maximizes this length over transformations of rank $r$ to define
$\ell(D,r)$, over all generated transformations to define $\ell(D)$, and
over digraphs on $[n]$ to define $\ell_{\max}(n,r)$ and $\ell_{\max}(n)$.
[Preprint, §3, p. 9](https://arxiv.org/pdf/1602.00935v1#page=9) ·
[Journal article, §4, p. 169](https://doi.org/10.1007/s10801-016-0703-9) ·
[Primary source note](../Library/Semigroups/cameron2017arcsemigroups.md)

## Motivation

The source gives bounds and formulas for special classes of digraphs.
A single bound for all simple digraphs would answer the question uniformly
in $D$ and in every attainable rank. The strong-component quotient gives
the partial order used below to count crossings. The resulting word-length
bound is $(3C+1)n^6$, where $C\ge1$ is an absolute constant from the directed
pebble theorem.

## Gap

Directed pebble motion tracks distinct labels on occupied vertices and
moves one label at a time into a vacant vertex. An effective arc in a word
can also merge fibers of the current transformation or move them between
strongly connected components (SCCs). The proof must bound the frequency
of those events and recover the exact final fiber at each vertex.
Nebel's Lemma 20 gives component compression for ordinary directed
pathfinding, whose moves preserve the number of labels. The argument for
arc words uses his strongly connected bound and explicitly handles each
merger. [Nebel, §7, Lemma 20, p. 26](https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf#page=26)

## Route

### The external directed labeled-pebble bound

In Nebel's author manuscript for *Artificial Intelligence* 328 (2024),
104063, §§3.1 and 3.3 define finite simple digraphs, injective placements of
a fixed set of labeled agents, and simple moves along arcs to vacant
vertices. Section 5, Lemma 6 gives polynomial plan length for solvable
simple-move instances on strongly connected digraphs. The following
paragraph gives the exponent five. In the notation used here, for any
strongly connected simple digraph of order $s$ and any two injective
placements of the same finite label set, if a directed simple-move
sequence joins the placements, then one of length at most $Cs^5$ joins the
same labeled endpoints. The constant $C$ is uniform in the graph, the label
set, and the placements. The arXiv version gives the corresponding
polynomiality statement as Theorem 5.
[Nebel, §§3.1, 3.3 and §5, Lemma 6, p. 12](https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf#page=12) ·
[arXiv:2210.04590v4, §3, Theorem 5](https://arxiv.org/pdf/2210.04590v4#page=7) ·
[Source note](../Library/Rewriting/nebel2024directedpebbles.md)

The directed witness gives an undirected witness on the underlying
connected graph. Theorem 2 of Kornhauser, Miller and Spirakis gives an
$O(s^3)$ bound to reach the exact labeled target by moving one pebble at
a time to an adjacent vacant vertex. Lean uses only the case of equal
occupied sets at the endpoints. It aligns any target with the source
occupied set by exchanges along simple paths, at cost at most $s^2$,
and undoes the alignment after applying the cubic bound. Intermediate
occupied sets may vary. The general cubic bound also appears in
Theorem 4 of Kornhauser's expanded report.
[Kornhauser, Miller and Spirakis, §2.4, Theorem 2, p. 247](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=7) ·
[Source note](../Library/Rewriting/kornhausermillerspirakis1984pebblemotion.md) ·
[MIT/LCS/TR-320, §3.1, pp. 13–14, and §3.3.4, pp. 41–42](https://dspace.mit.edu/handle/1721.1/149593)

An undirected step in the direction of an arc is already a simple
directed move. For a step against the arc, the reverse step is legal
from the desired post-move placement back to the current one. Nebel's
Proposition 4 in the journal manuscript, Proposition 3 in the arXiv
version, simulates the inverse of this legal step in $O(s^2)$ directed
simple moves. Take a directed cycle of length $d\le s$ containing the
arc. Before the legal step, at least one cycle vertex is vacant. Move
each consecutive run of pebbles forward, starting with its pebble whose
successor is vacant. This advances each of the $k<d$ cycle pebbles by one
vertex, using one move per pebble. The legal step begins one such run,
so complete the translation and repeat it $d-1$ more times. Each labeled
pebble returns to its starting vertex in $dk-1\le s^2$ moves after the
given step, with all vertices outside the cycle fixed. The same
argument covers a directed 2-cycle. The cubic undirected length and
quadratic overhead give the uniform fifth-power bound. Both one and
multiple holes are covered. A placement with no agents or no holes
has only the original state reachable by simple moves, with length zero.
This also covers singleton SCCs.
[Nebel, §5, Proposition 4, pp. 11–12](https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf#page=11) ·
[arXiv:2210.04590v4, §3, Propositions 2–3 and Corollary 4](https://arxiv.org/pdf/2210.04590v4#page=6)

### Fibers and events

Fix a witness word $w$ and let $f_t$ be the transformation after its
first $t$ letters, with $f_0$ the identity. Put the block
$B_v=f_t^{-1}(\{v\})$ at vertex $v$. When the next arc is $u\to v$,
$f_{t+1}=e_{uv}\circ f_t$. If $B_u$ is empty, the arc has no effect and
can be erased. Otherwise the arc moves the entire source block and empties
$u$. If $v$ is occupied, it replaces the destination block by the union
of the two blocks. Every merger reduces rank by exactly one. For
$r=|\operatorname{im}\alpha|$, the number of mergers is $M=n-r$.

Count each merger and each effective crossing between SCCs as an event.
A crossing that merges blocks is one event. In the condensation DAG,
the component trajectory of each original input can visit each SCC at
most once after consecutive repeats are suppressed. This holds even
after its block merges, since it continues along the trajectory of the
merged block. If $q$ is the number of SCCs and $X$ is the number of
crossings, charge each crossing to one original input in its nonempty
source block. The event count $E$ then satisfies

$$
X\le n(q-1),\qquad E\le X+M\le n(q-1)+n-r\le n^2-r.
$$

Every other effective letter moves an entire block along an internal arc
into a hole. Between events touching an SCC, the collection of its
nonempty blocks is fixed. Give each pebble the label consisting of its
block of original inputs. The induced digraph on the SCC is strongly
connected. Every vertex on a path joining two vertices of the SCC can
reach and be reached from them, so that path stays inside the SCC.
Project the witness to its internal moves on that interval. This
witnesses reachability between the two injective placements of exactly
those labels, so on an SCC $S$ the external theorem supplies a
replacement of length at most $C|S|^5$.

### Global intervals and component intervals

One can retain all $E$ events in order and compress all $E+1$ global gaps,
including the first and last. Within a gap the components have disjoint
supports, and the sum of local replacement lengths is at most
$C\sum_S |S|^5\le Cn^5$. Since $r\ge1$, there are at most $n^2$ gaps.
This gives $n^2(Cn^5+1)\le(C+1)n^7$.

For the sixth-power bound, cut the projected history of each $S$ only at
events touching $S$. A crossing touches both components, while an
internal merger touches its own component. Events elsewhere leave the
local placement unchanged and can occur between the internal moves of
one local interval. Retain the global event order. Immediately before
each event, execute the pending replacement in each component it touches.
These replacements have disjoint supports. By induction, the starting
state in each touched component agrees with the original state just after
its previous touching event, or with the initial state if there was no
previous event. Each replacement ends at the original state just before
the current event. The retained arc therefore reproduces the same local
states after the event, including the same union if it merges two blocks.
An untouched component stays at its own last such state. After replaying
the last event, execute each component's terminal replacement. The final
placement of every full fiber agrees with the witness, so the new word
evaluates to $\alpha$ pointwise.

Let $x_S$ be the number of crossings touching $S$ and $i_S$ the number
of internal mergers in $S$. There are $x_S+i_S+1$ local intervals
including the initial and terminal ones. Each original input enters $S$
at most once and leaves $S$ at most once, so charging crossings to
entering or leaving inputs gives $x_S\le2n$. Also $i_S\le n-r$.
A crossing with a merger contributes to $x_S$ at both ends. It
contributes to neither component's internal-merger count. Since
$|S|^5\le n^4|S|$ and the SCC orders sum to $n$,

$$
\begin{aligned}
|w'|
&\le E+C\sum_S(x_S+i_S+1)|S|^5\\
&\le n^2-r+C(2n+n-r+1)n^5\\
&\le (3C+1)n^6.
\end{aligned}
$$

In a nonempty witness the first arc has two occupied, distinct endpoints
and is a merger. It is retained, so the representative is nonempty.
Rank cannot increase, and the same transformation has the same rank
$r\in\{1,\ldots,n-1\}$. Thus the estimate holds for $\ell(D,\alpha)$ and
passes to $\ell_{\max}(n,r)$ for each attainable rank and to
$\ell_{\max}(n)$. The proof covers disconnected as well as connected
digraphs. For an edgeless digraph the semigroup claim is vacuous. If the
empty word is adjoined, it represents the identity with length zero,
the only full-rank case.

## Falsifier

An interval replacement must match the position of each full fiber.
With two labeled pebbles at distinct sites, swapping the labels keeps the
occupied set fixed while changing both images. An occupied-set match
alone therefore fails. The sixth-power estimate also requires the bound
on events *touching each component*. Cutting at all global events
instead gives the seventh-power estimate above.

## Evidence

`D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.PebbleBound`
takes a common natural constant $C$. It quantifies over finite vertex and
label types, a loopless digraph with directed reachability between every
ordered pair, an injective starting placement, and a target reachable by
labeled hole moves. The conclusion is a walk of length at most $Cs^5$
between those placements. Reachability preserves injectivity. Empty
vertex types, if admitted by the Lean quantifiers, have equal endpoints
whenever a placement exists and use a zero-length walk.

`D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.polynomial_word_bound`
assumes `PebbleBound C` and gives a nonempty word of length at most
$(C+1)n^7$ for each generated full transformation on a finite loopless
digraph of order $n\ge2$.
`D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.result` derives
`D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.PolynomialWordLength`
from the existence of a natural $C$ satisfying that premise.
[Lean source](../D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound.md)

In `DirectedPebbleReduction`, `reverse_holeStep` proves the quadratic
inverse bound for every legal directed hole step in a finite strongly
connected digraph. `UndirectedEqualOccupiedCubic C` asks for one natural
$C$ covering all connected simple undirected graphs on `Fin s` and all
reachable injective pairs of `Fin p` placements with $0<p<s$ and equal
occupied sets. The bound is $Cs^3$ between the exact labeled endpoints.
`pebbleBound_of_undirected` derives `PebbleBound (C+1)` from this premise,
and `result` derives `PolynomialWordLength` from the existence of such
a $C$. Applying the quantitative word theorem then gives a nonempty
word of length at most $(C+2)n^7$, evaluated from the identity in
left-to-right order to the full generated transformation on any finite
simple digraph of order $n\ge 2$.
[Directed reduction](../D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.md)

Lean uses global intervals. Its potential is the rank deficit
$n-|\operatorname{im} f|$ plus $\sum_x |A(f(x))|$, where $A(v)$ is the
set of vertices that can reach $v$. Vertices have equal ancestor sets
exactly when they belong to the same SCC. An effective crossing strictly
increases the ancestor-set sum, a merger increases the rank deficit,
and both terms are monotone. The potential starts at no less than $n$
and is at most $n^2+n-1$, bounding the number of events by $n^2-1$.
The proof compresses the intervening global intervals using the local
hypothesis and the bound on the sum of fifth powers.

## Triage

The source question has an affirmative paper proof with bound
$(3C+1)n^6$ using Nebel's published simple-move theorem. The Lean result
gives $(K+2)n^7$ conditional on the undirected cubic premise with
coefficient $K$.
[Issue #36897](https://github.com/the-omega-institute/trureturing/issues/36897)

## ASSUMED-UNVERIFIED

An unconditional kernel proof of the polynomial word bound still needs
the general undirected equal-occupied-set cubic bound. The cited
Theorem 2 supplies it in the literature.
The component scheduling argument giving the sixth power is presented
above as a paper proof. The optimal exponent and shortest-word complexity
are outside these results. The supplied literature check covered arXiv
title searches and seven indexed OpenAlex citing records. It found
related work on the structure of digraph-generated semigroups and on
semicomplete digraphs, with no direct settlement found in that scope.
Publication priority remains unverified.
[OpenAlex citation records](https://api.openalex.org/works?filter=cites:W2255155235) ·
[Structural aspects of semigroups based on digraphs](https://doi.org/10.5802/alco.56) ·
[Transformation semigroups generated by semicomplete digraphs](https://doi.org/10.1007/s00233-021-10236-4)
