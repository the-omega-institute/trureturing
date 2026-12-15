---
slug: basic-potocnik-2026-degree-thirteen-connectivity
bibkey: basicpotocnik2026twoedgeorbits
doi: 10.48550/arXiv.2612.18646
url: https://arxiv.org/abs/2612.18646v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Brooks/Cuts.exists_unreachable_of_notConnected
---

# Minimum vertex connectivity at degree thirteen

## Problem

> For such primes d, we do not know the smallest vertex-connectivity of a connected d-valent
> graph with at most two edge orbits.

Bašić and Potočnik ask this for primes $d\geq13$ with $d\equiv1\pmod 6$.
At $d=13$, the minimum is $12$ over all finite connected simple
13-regular graphs whose full automorphism group has at most two orbits
on unordered edges. Every such graph has vertex connectivity at least
$12$, and a graph on $16$ vertices attains $12$. [arXiv:2612.18646v1, §6, p. 15](https://arxiv.org/pdf/2612.18646v1#page=15) · [Issue #44475](https://github.com/the-omega-institute/trureturing/issues/44475)

## Motivation

Below the common degree, a minimum separator leaves two mutually
unreachable vertices. The component of one survivor gives a fragment,
and a smallest fragment is an atom. Deletion leaving at most one
survivor costs at least the common degree, so Lean's separator convention
agrees with the cut used in the lower-bound argument. [Minimum separators and cut reachability](../D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity.lean)

## Gap

At degree $13$ the authors obtain $\kappa\geq11$ by Corollary 6. Their
24-vertex lexicographic product $K_{6,6}[K_2]$ in §5.3 has
$\kappa=12$. The census result reported in §6 puts the minimum at $12$
for graphs on at most $48$ vertices with exactly two edge orbits.
The unrestricted degree-13 lower bound requires excluding $\kappa=11$
for every finite order with at most two edge orbits. [arXiv:2612.18646v1, §6](https://arxiv.org/pdf/2612.18646v1#page=15)

## Route

Suppose $\kappa\leq11$. The proof uses the prime degree and the
two-orbit hypothesis to make all vertices lie in atoms. The boundary of
an atom is a union of $m\geq2$ equal-sized atoms, so $\kappa=ma$ for
atom size $a$. The bound $13\leq a-1+\kappa$ leaves only $10$ and
$11$. Primality excludes $11$ because both factors exceed one. At $10$,
the only possible factors are $m=2$ and $a=5$. The edges leaving atoms
form a single orbit, from which the two boundary atoms receive equal
numbers of edges from the given atom. The atom's degree sum is even
because internal edges count twice and the two boundary counts agree.
The degree sum $5\cdot13$ contradicts this parity.

For attainment, join four copies of two disjoint edges, adding all
edges between distinct parts. This is the four-part specialization
`MatchingJoin.matchingJoin 4`, with the vertices relabeled on `Fin 16`.
Each vertex has one neighbor in its part and twelve across the other
parts. Part permutations and the matching symmetries give the two edge
representatives. Deleting three whole parts leaves the two disjoint
edges of the fourth. [Matching join construction](../D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.lean) · [Atom and boundary sources](../Library/GraphMetrics/basicpotocnik2026twoedgeorbits.md)

## Falsifier

A finite connected simple 13-regular graph with at most two unordered
edge orbits under its full automorphism group and a separator of size
at most $11$ would refute the universal lower bound. A failure of the
degree, orbit cover, connectedness or cut claim for the four-part join
would invalidate that witness.

## Evidence

`D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen`
pairs the universal lower bound with attainment on a carrier of
$16$ vertices. The two edge representatives range over the unordered
edge set and their images range over automorphisms of the whole graph.
The upper bound follows from an explicit size-$12$ cut. The universal
bound applied to the witness gives equality. [Lean statement and proof](../D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.lean)

## Triage

**Proved at prime degree.** In every finite connected simple graph of
prime common degree with at most two unordered edge orbits under its
full automorphism group, connectivity below the degree implies that the
atoms partition the vertices. Each atom boundary then consists of
$m\geq2$ atoms of common size $a$, with $\kappa=ma$.
[Atom cover and boundary lemmas](../D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.lean)

**Proved at degree 13.** Under the assumption $\kappa\leq11$, the
factorization and the degree bound leave only $(\kappa,m,a)=(10,2,5)$.
The five-vertex atom sends equally many edges to its two boundary atoms,
so its degree sum must be even, contradicting $5\cdot13$. The repository
theorem settles the degree-13 instance of the first question in §6 with
minimum $12$, attained on $16$ vertices.
[Degree-13 proof](../D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.lean)

**Unresolved here.** The minima for the other primes $d\geq13$ with
$d\equiv1\pmod 6$ in the first question of §6 remain undetermined by
these results. [arXiv:2612.18646v1, §6](https://arxiv.org/pdf/2612.18646v1#page=15)

## ASSUMED-UNVERIFIED

Literature priority beyond arXiv v1 and the sources identified in the
preregistration is unverified. [Issue #44475](https://github.com/the-omega-institute/trureturing/issues/44475)
