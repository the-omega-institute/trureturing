---
slug: basic-potocnik-2026-shape-l-nonattainment
bibkey: basicpotocnik2026twoedgeorbits
doi: 10.48550/arXiv.2612.18646
url: https://arxiv.org/abs/2612.18646v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Brooks/Cuts.exists_unreachable_of_notConnected
---

# Nonattainment of the least prime divisor in shape (L)

## Problem

> We do not know whether the bound p(d) can be attained by a graph of shape (L).
> It may thus be worth determining the smallest possible vertex-connectivity
> of a d-valent graph of shape (L).

Bašić and Potočnik ask this in §6, printed page 15 of arXiv:2612.18646v1.
This dossier addresses composite-degree nonattainment and the exact minima
at degrees four, six, eight, nine, and ten, at even degrees at least twelve
congruent to zero or two modulo six, and at degrees $d=3q+1$ where
$q=p^e$, $p\ge3$ is prime, and $e\ge1$ is an integer. For every composite
integer $d$, every finite connected simple
$d$-regular graph $G$
of shape (L) satisfies $\kappa(G)\ge p(d)+1$, where $p(d)$ is the least
prime divisor of $d$. Shape (L) uses the full automorphism group. It has
two vertex orbits $U,W$ and two unordered edge orbits, one inside $U$ and
one between $U$ and $W$. The statement covers both versions (L1) and (L2)
of Lemma 7. The minimum connectivity among these graphs is three at degree
four, four at degree six, five at degrees eight and nine, and six at degree ten
and throughout the stated degree families. For $e\ge2$, the first
prime-power parameter is $q=3^2=9$, giving degree $28$.
[Original question](https://arxiv.org/html/2612.18646v1#S6.p2.1) · [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420) · [Issue #44430](https://github.com/the-omega-institute/trureturing/issues/44430) · [Issue #44468](https://github.com/the-omega-institute/trureturing/issues/44468) · [Issue #44503](https://github.com/the-omega-institute/trureturing/issues/44503) · [Issue #44520](https://github.com/the-omega-institute/trureturing/issues/44520) · [Issue #44511](https://github.com/the-omega-institute/trureturing/issues/44511)
[Degree-nine question #44560](https://github.com/the-omega-institute/trureturing/issues/44560)
[Prime-power question #44591](https://github.com/the-omega-institute/trureturing/issues/44591)

## Motivation

Below the common degree, a minimum cut leaves two mutually unreachable
survivors. The `CutReach` relation after deleting that cut gives one
survivor's component, from which a fragment is extracted. In the regular
shape (L) setting there is a nonneighbor, so deleting a vertex's $d$
neighbors gives a disconnecting cut. Deletion leaving at most one
survivor costs at least $d$, so allowing that convention in Lean
preserves the paper's connectivity. [Minimum separators and cut reachability](../D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity.lean)

## Gap

Theorem 2, Case I gives the bound $p(d)$. Corollary 3 gives
$\kappa(G)=d=p(d)$ at prime degree whenever a shape (L) graph exists.
The regular hub graphs of §5.2, Proposition 16, give composite-degree
attainment in shape (P) by taking $q=p(d)$ in Theorem 4(i).
Shape (L) requires transitivity on the edges inside $U$, which puts an
additional constraint on equality. [Proposition 16](https://arxiv.org/html/2612.18646v1#Thmtheorem16) · [Theorem 4(i)](https://arxiv.org/html/2612.18646v1#Thmtheorem4)

## Route

Assume $\kappa\le p(d)$. Each atom has size greater than $d/2$ and
cannot fit in one atom boundary of size $\kappa$. Atom containment then
excludes every boundary vertex from all atoms. Crossing-edge transitivity
excludes crossing edges within atoms. Regularity rules out atom vertices
in $W$, so the atoms partition $U$.

At each vertex in $W$, the neighbor intersections with atoms have the
same positive size $t$. At a vertex on an atom boundary at least two
atoms contribute, so there are $k\ge p(d)$ such intersections and
$d=kt$. For an atom of size $a$, the common positive number $r$ of
crossing neighbors of each atom vertex satisfies $ar=\kappa t\le d$.
Since $2a>d$, we have $r=1$. The internal degree $d-1$ and $a\le d$
force a clique of size $d$. Cancelling $t$ gives $\kappa=k=p(d)$
and $t\ge2$. Some clique edges share the same unique neighbor in $W$
and some have different unique neighbors. This invariant contradicts
the single unordered orbit on internal edges.

At degree six the composite bound leaves connectivity three to exclude.
With a separator of size three the same counts give $ar=3t$ and $6=kt$
with $k\ge2$. Thus $t\le3$. The bounds $a\ge4$ and $a\ge7-r$
force $r=1$, and then $t$ is two or three. The first case gives the
six-vertex clique and the same edge-orbit obstruction. The second
gives a five-regular induced graph on nine vertices. Handshaking
requires an even number of odd-degree vertices. [Fragment and counting sources](../Library/GraphMetrics/basicpotocnik2026twoedgeorbits.md)

At degree eight, the composite bound leaves connectivity three and four
to exclude. The counts $ar=\kappa t$ and $8=kt$ with $k\ge2$, together
with $a\ge9-\kappa$ and $a\ge9-r$, give $(\kappa,a,r,t)$ equal to
$(3,12,1,4)$, $(4,8,1,2)$, $(4,16,1,4)$, or $(4,8,2,4)$. With $a=8$
and $r=1$, the clique obstruction applies. With $r=1$ and $t=4$, the
internal degree seven forces some edge to join vertices with different
crossing neighbors. Edge transitivity forces this for every internal edge.
Odd degree gives directed-edge transitivity by counting the two directed
degrees of an orientation defined by an orbit. The seven internal neighbors
would then split into at most three equal nonempty fibers of size at most
four over the crossing-neighbor labels, which is impossible. For $r=2$,
the labels are pairs of boundary vertices. Counting their intersections
with a fixed label gives $6=6c+m$, with common edge intersection size $c$
and intersection size $m\le2$ at the unique nonneighbor. Thus $c=1$
and $m=0$, forcing eight distinct pairs from a set of four.

At degree ten the composite bound gives $\kappa\ge3$. If $\kappa\le5$,
choose an atom, a smallest fragment for a minimum separator. Its size
$a$, the crossing degree $r$ of its vertices, and the number $t$ of its
neighbors at each boundary vertex satisfy $ar=\kappa t$ and $10=kt$.
Each boundary vertex meets $k\ge2$ atoms. The size bounds
$a\ge11-\kappa$ and $a\ge11-r$ leave five possibilities for
$(\kappa,a,r,t)$.

- $(3,15,1,5)$ gives internal degree nine on fifteen vertices, violating
  the handshaking lemma.
- $(4,20,1,5)$ gives four parts of size five, labeled by the unique
  crossing neighbor. The odd internal degree nine gives transitivity on
  directed internal edges. A vertex stabilizer is transitive on its nine
  neighbors, and at least one of them lies outside its own part. Thus all
  nine lie in the other three parts, in equal nonempty groups of size at
  most five. The only possibility is three neighbors in each part. Between
  any two parts the edge relation is cubic, and the stabilizer of a left
  vertex $x$ that preserves both parts acts transitively on its three right
  neighbors. The bipartite complement has degree two on each side. If
  the two right complement neighbors of $x$ have distinct other left
  complement neighbors, each of those two
  left vertices has one further complement edge into the three actual
  neighbors of $x$. The stabilizer preserves this set of two edges, so
  transitivity would make their total divisible by three. Hence the two
  right complement neighbors have a common other left neighbor. Each
  class of left vertices with identical complement neighborhoods then has
  size two, contradicting the left part size five.
- $(4,10,2,5)$ gives each atom vertex a pair of boundary labels and eight
  internal neighbors. For a fixed vertex, each of its two labels occurs at
  four other vertices. Counting intersections with its label pair gives
  $8=8c+m$, where $c$ is the common intersection size on internal edges
  and $m\le2$ is the intersection size at the unique distinct nonneighbor.
  Thus $c=1$ and $m=0$. All ten label pairs would be distinct, but a
  four-element boundary supplies just six pairs.
- $(5,10,1,2)$ gives a ten-vertex clique. Some edges have endpoints sharing
  their unique crossing neighbor, while others have endpoints with
  different crossing neighbors. This contradicts the single internal edge
  orbit.
- $(5,25,1,5)$ gives internal degree nine on twenty-five vertices, again
  violating the handshaking lemma.

At degree twelve, the atom counts under $3 \le \kappa \le 5$ give
$r=1$ or $(\kappa,a,r,t)$ in $\{(4,12,2,6),(5,15,2,6),(5,10,3,6)\}$.
For $r=1$, label each atom vertex by its unique boundary neighbor. Each
label occurs at most six times because $12=kt$ and $k\ge2$. Thus every
vertex has an internal neighbor outside its own label class among its
eleven internal neighbors. Odd internal degree gives transitivity on
directed internal edges, so the stabilizer of a vertex is transitive on
its internal neighbors. It fixes the vertex's own label and permutes the
other labels. All eleven neighbors therefore lie in at most four equal
nonempty label fibers of size at most six, contradicting primality of
eleven. For $r>1$, the sum of label intersection sizes against all other
atom vertices is $r(t-1)$. For pairs it is ten. The ten internal neighbors
have a common intersection size, and at most four distinct nonneighbors
each contribute at most two. The common size is therefore one and each
nonneighbor contributes zero. All labels are distinct, exceeding the
number of pairs. For triples the atom is a ten-vertex clique and its
common intersection size $c$ would satisfy $9c=15$.

For $d=3p+1$ with $p$ prime and at least three, primality implies that
$p$ is odd. At $p=3$, the degree-ten theorem gives the lower bound. For
$p\ge5$, a cut of size at most five again forces $r\le 2$. For $r=1$,
the same argument for odd internal degree gives equal nonempty neighbor
fibers over other labels. At internal degree $3p$, each vertex has $p$
neighbors in each of three other label fibers. Then $t\ge p$ and
$3p+1=kt$ with $k\ge2$ force $k=2$, so each label fiber has size
$t=(3p+1)/2$. With five boundary labels, every vertex omits one other
label. For any vertex $y$ in a label fiber, choose an internal neighbor
$x$ of $y$. The stabilizer of $x$ preserving the fiber of $y$ acts
transitively on the $p$ neighbors of $x$ in that fiber and permutes their
omitted labels. These omissions exclude the label of $y$ by definition
and the label of $x$ by adjacency. The number of omission classes is
therefore at most three and divides $p$, so all $p$ neighbors omit the
same label as $y$. Every omission realized in a fiber thus occurs on at
least $p$ vertices. Since $t<2p$, the omission is constant on each fiber,
and the simple cubic quotient on five labels contradicts handshaking.
With four labels, a pair of fibers forms a $p$-regular bipartite relation.
Left transitivity makes the size of an equal-neighborhood class divide
both $t$ and $p$, so it equals one. A left vertex stabilizer acts
transitively on its $p$ neighbors and contains an element of order $p$.
If its right projection were trivial, each left vertex and its image
would have the same neighborhood, forcing the whole element to be the
identity. The right projection is a single $p$-cycle and at least two
left vertices are fixed. Each fixed vertex has $p$ neighbors, more than
the $t-p$ right vertices outside the cycle, so its neighborhood is the
cycle's support. This contradicts the singleton classes. For $r=2$,
the pair-label argument again applies with $t=d/2$
and more atom vertices than the at most ten boundary pairs.

## Falsifier

A finite connected simple composite-degree regular graph of shape (L)
with connectivity at most $p(d)$ would refute the scoped proposition.
An automorphism moving a degree-four matching vertex to an independent
vertex, or any failure of the stated degrees, orbits or size-three cut,
would invalidate the degree-four construction. A connected simple 6-regular
graph of shape (L) with connectivity at most three would refute the
degree-six bound. The degree-six construction requires degree six,
two vertex orbits, two unordered edge orbits, and a separating set of four.
A connected simple 8-regular graph of shape (L) with connectivity at most
four would refute the degree-eight bound. The degree-eight construction
requires the stated degree, vertex and edge orbits, and a five-vertex cut.
A finite connected simple 9-regular graph of shape (L) with connectivity
at most four would refute the degree-nine bound. The 50-vertex witness
requires degree nine, the stated orbits under the full automorphism group,
and a separating set of five.
A finite connected simple 10-regular graph of shape (L) with connectivity
at most five would refute the degree-ten lower bound. The degree-ten
witness requires degree ten, the stated vertex and unordered edge orbits
under the full automorphism group, and a six-vertex separating set.
A finite connected simple 12-regular graph of shape (L) with connectivity
at most five would refute the degree-twelve bound. The degree-twelve
witness requires degree twelve, the stated vertex and unordered edge orbits
under the full automorphism group, and a six-vertex separating set.
A finite connected simple $(3p+1)$-regular graph of shape (L) with
connectivity at most five for a prime $p\ge3$ would refute the
prime-parameter lower bound. Its attaining construction requires the
stated degree, full-group orbits and a six-vertex separating set.
A finite connected simple $(3p^e+1)$-regular graph of shape (L) with
connectivity at most five for a prime $p\ge3$ and integer $e\ge2$ would
refute the prime-power lower bound. Its witness must have the stated
degree, full-group orbits and a six-vertex separating set.

## Evidence

`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity`
is the universal inequality. The same module's `exists_degree_four_shapeL`
certifies the sharp instance. Join two disjoint edges to an independent
set of three vertices. The matching and crossing edges have three and
one common neighbors, respectively. This distinguishes the matching
vertices intrinsically. Matching symmetries and independent-set
permutations give the required orbit transitivity. Deleting the three
independent vertices gives the upper bound of three, and the universal
inequality gives the lower bound. [Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.lean)

The companion module proves `four_le_vertexConnectivity_of_degree_six`
and `exists_degree_six_shapeL`. The latter joins two triangles to four
independent vertices. Triangle edges have five common neighbors and
crossing edges have two. The full group therefore preserves the two
parts. Permutations of the triangles and of the independent vertices
give transitivity on the claimed orbits. Deleting the independent
vertices separates the triangles. [Degree-six Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix.lean)

The degree-eight module proves `five_le_vertexConnectivity_of_degree_eight`
and `exists_degree_eight_shapeL`. The witness joins two disjoint
four-vertex cliques to a five-vertex independent set. Clique edges have
seven common neighbors and crossing edges have three. This distinguishes
the clique vertices under the full automorphism group. Permuting the
cliques, their vertices, and the independent set gives the required
transitivity. Deleting the independent set separates the cliques.
[Degree-eight Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.lean)

The degree-nine module proves `five_le_vertexConnectivity_of_degree_nine`
at arbitrary finite order and `exists_degree_nine_shapeL` on 50 vertices.
A hypothetical four-vertex cut forces an atom with four boundary labels,
each occurring three times. Each atom vertex has eight internal neighbors,
all across labels, and a unique nonneighbor of another label. Directing edges
toward the two neighbors with that nonneighbor's label gives out-degree two.
Edge transitivity gives in-degree at least six, contradicting double counting.
The witness attaches three copies of the line graph of $K_6$ to five
independent hubs by the cyclic one-factorization. The finite orbit certificate
supplies transitivity through explicit graph automorphisms. Common-neighbor
counts of four and zero distinguish the two edge types under the full group.
Removing the five hubs separates the copies.
[Degree-nine Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.lean)

The degree-ten module proves `six_le_vertexConnectivity_of_degree_ten`
and `exists_degree_ten_shapeL`. The sixteen-vertex witness joins two
disjoint copies of $K_5$ to an independent set of six vertices. Each
clique vertex has four clique neighbors and six crossing neighbors. Each
independent vertex has ten crossing neighbors. The clique vertices are
exactly the vertices incident to an edge with nine common neighbors.
Crossing edges have four common neighbors, so the full automorphism group
preserves the two parts. Swapping the cliques, permuting vertices within
them, and permuting the independent vertices gives the required vertex and
edge transitivity. Deleting the six independent vertices separates the
cliques. The lower bound then gives connectivity six.
[Degree-ten Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.lean)

The degree-twelve module proves `six_le_vertexConnectivity_of_degree_twelve`
and `exists_degree_twelve_shapeL`. The construction uses two copies of the
categorical product $K_3 \times K_6$ and six independent vertices indexed by
a triangle label and a bit. Each independent vertex attaches to the six
vertices with its triangle label in each copy. Internal edges have four
common neighbors and crossing edges have zero, so every automorphism
preserves the two vertex parts. Apply the same triangle-label permutation
simultaneously in both product copies and on the independent vertices.
Permuting the copies, the six-clique labels in both copies together, and
the bit labels independently of the triangle labels gives the remaining
symmetries needed for vertex and edge transitivity. Removing the six
independent vertices separates the product copies.
[Degree-twelve Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.lean)

The 42-vertex graph is isomorphic to row 5772 of `two_n42.g6` in Nino Bašić's
census. It has 180 product edges and 72 crossing edges.
[Census](https://graphsym.net/) · [Two-edge-orbit archive](https://atlas.graphsym.net/SmallNumberOfEdgeOrbits/two-edge-orbits.tar.bz2)

The even-degree module proves `six_le_vertexConnectivity_of_even_degree`
and `exists_even_degree_shapeL` for even $d \ge 12$ with $d \equiv 0$ or
$2 \pmod 6$. Above degree twelve, a cut of size at most five forces
$r \le 2$. When $r=1$, the internal neighborhood splits into equal
nonempty label fibers, and their number lies between two and four and
divides $d-1$. Only three is odd, and the residue of $d$ excludes it.
When $r=2$, counting forces $t=d/2$. Disjoint labels on internal edges
would leave too few vertices to support the internal degree. The
intersection count then forces every label pair to be distinct, although
there are more atom vertices than available pairs. The witness replaces
$K_6$ in each product copy by $K_{d/2}$ and has the same six-vertex cut.
[Even-degree Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.lean) · [Issue #44549](https://github.com/the-omega-institute/trureturing/issues/44549)

The same module proves `six_le_vertexConnectivity_of_three_mul_prime_add_one`
and `exists_three_mul_prime_add_one_shapeL` for primes $p\ge3$.
The attaining graph uses two copies of $K_3\times K_{(3p+1)/2}$ and the
same six independent vertices. At $p=3$ the product uses $s=5$ and the
frozen degree-ten bound applies to this graph. Deleting the six independent
vertices separates the copies, and the lower bound gives equality.
[Prime-parameter Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.lean) · [Issue #44557](https://github.com/the-omega-institute/trureturing/issues/44557)

For $q=p^e$ with prime $p\ge3$ and integer $e\ge2$,
`six_le_vertexConnectivity_of_three_mul_prime_power_add_one` gives the
universal lower bound $\kappa(G)\ge6$ at degree $3q+1$ under the same
shape (L) hypotheses. In the single-crossing case the label fibers
have size $t=(3q+1)/2$. With four labels, a Sylow $p$-subgroup of a
left vertex stabilizer is transitive on its $q$ neighbors in a second
fiber. The number of fixed left vertices is congruent to $(p+1)/2$
modulo $p$, so at least two are fixed. Since $t-q<q$, both of their
invariant neighborhoods must be that same orbit, contrary to
neighborhood injectivity. With five labels, the label quotient is
complete by regularity and handshaking. The four omission classes
in each fiber are equally large. The $q$ neighbors in any adjacent
fiber include vertices with the same omission as the source and
vertices with a different omission, contradicting arc transitivity.

`exists_three_mul_prime_power_add_one_shapeL` attains the bound using
two copies of $K_3\times K_t$ and the six independent vertices as a
cut. In the first instance $p=3$, $e=2$, so $t=14$ and the
degree is $28$. [Prime-power Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimePower.lean) · [Original question, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)

## Triage

The typed Scribe resolution records the composite-degree nonattainment
clause as proved and binds it to the frozen lower-bound theorem. The same
module certifies sharpness at degree four. The companion modules give the
exact minima at degrees six, eight, nine, ten, and twelve by universal bounds
and connected examples. The typed Scribe resolution includes the frozen
lower-bound and sharpness theorems for degrees eight, nine, ten, and twelve.
[Issue #44503](https://github.com/the-omega-institute/trureturing/issues/44503) · [Issue #44520](https://github.com/the-omega-institute/trureturing/issues/44520) · [Issue #44511](https://github.com/the-omega-institute/trureturing/issues/44511)

The even-degree companion gives exact minima both for the residue classes
zero and two modulo six starting at twelve and for $d=3p+1$ with $p$
prime and at least three.
[Issue #44549](https://github.com/the-omega-institute/trureturing/issues/44549) · [Issue #44557](https://github.com/the-omega-institute/trureturing/issues/44557)

The prime-power companion binds both the lower bound and the attaining
witness for $d=3p^e+1$ with $p\ge3$ prime and $e\ge2$.
[Prime-power Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimePower.md) · [Issue #44591](https://github.com/the-omega-institute/trureturing/issues/44591)

## ASSUMED-UNVERIFIED

This dossier leaves the exact minima at even degrees $d \ge 12$ with
$d \equiv 4 \pmod 6$ for which $(d-1)/3$ has at least two distinct
prime divisors, and at odd composite degrees other than nine
unresolved. Literature priority beyond the
versioned paper and the screens
recorded in the preregistration remains unverified. [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420)
