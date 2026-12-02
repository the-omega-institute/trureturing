---
bibkey: sadhukhan2026locating
authors: Arpan Sadhukhan; Sagnik Sen
year: 2026
title: "Locating a Seymour vertex in oriented graphs having minimum outdegree at most 7"
doi: null
url: https://arxiv.org/abs/2606.30588v2
claim: "Theorem 1.2 constructs, for all positive integers q and r, an oriented graph with minimum outdegree 3r+2 and exactly q minimum-outdegree vertices, such that every Seymour vertex has directed distance greater than r-1 from every minimum-outdegree vertex. Theorem 1.3 shows that, if every nonempty induced subgraph of a finite oriented graph has a Seymour vertex, every root reaches a global Seymour vertex within its own original outdegree."
strata_touched:
  - D5/S3/Combinatorics/Graph/SeymourSharpness/Family
  - D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
  - D5/S3/Combinatorics/Graph/SeymourSharpness/GapLocation
license: citation-only
triage: anchor
---

# Directed distance from minimum roots to Seymour vertices

## Verified locator

URL: https://arxiv.org/abs/2606.30588v2

Version: arXiv:2606.30588v2. Theorem 1.2 states the all-positive-parameter
sharpness construction. Section 3 gives its block sizes, adjacency relation,
first and exact second neighborhood counts, and distance lower bound.
Theorem 1.3 is the conditional arbitrary-root outdegree-radius theorem;
Section 4 gives its finite shrinking-boundary proof.
The raw `main.tex` member of the source archive at
`https://arxiv.org/src/2606.30588v2` contains 110,326 bytes and has SHA-256
`6bd357eee3d9d868131d42024d6463c918ff5bb819c50ef332ce7d9a9bdfe27d`.

## Construction and exact attainment

Write delta = 3r+2. There are r+3 blocks of sizes
`q, delta, delta-1, ..., delta-r, 2delta+1`. Block zero is independent.
Every other block of size n carries the circulant on ZMod n with offsets
from one through floor((n-1)/2). Complete cross edges follow the directed
cycle of blocks, with no other cross edges.

The internal first and exact second degrees are both floor((n-1)/2).
Consequently a vertex of block i has global degrees
`t_i+n_(i+1)` and `t_i+n_(i+2)`, with cyclic subscripts and t_0=0.
Precisely block zero has outdegree delta. For 1<=i<=r, the degree is
`floor((delta-i)/2)+delta-i`, which exceeds delta. The final two block
degrees are `r+2delta+1` and `delta+q`.

Blocks with index less than r are not Seymour, since their exact second
degree is one less than their first degree. Block r is Seymour because
its second successor block has size 2delta+1. Every edge stays in its
block or advances one block. Thus no walk shorter than r reaches a
Seymour vertex from block zero. Successive complete cross edges through
nonempty blocks give a length-r walk to block r from every minimum root.
This establishes exact attainment in the same constructed graph.

## Formal scope and attribution

This is known substantive mathematics, not a resolution of the proposed
universal upper bound for arbitrary oriented graphs. The exact equality
uses the source's block r in addition to its stated lower bound.
The formal family also includes r=0, where each minimum root is already
Seymour and its zero-length walk gives attainment. Positivity of q
ensures finite cluster carriers and a positive number of minimum roots.
Orientation alone does not require positivity of q.

The reusable `composition_degrees` interface has additional scope beyond
the cited finite construction. Its index type and dependent fibers live
in independent universes, and the index type may be infinite. Under an
asymmetric base relation, nonempty fibers, and singleton first and exact
second base neighborhoods at the root, only the root fiber and the two
corresponding neighbor fibers must be finite. Other fibers and the total
dependent-sum carrier may be infinite. This scope belongs to the library
interface; it is not attributed to the paper and carries no novelty claim.

The formal exact second neighborhood excludes the root and all its first
outneighbors and requires an actual two-edge witness. Both walk bounds
quantify over the same relation and the same minimum root. A proved
finite reindexing gives the final relation on Fin n. No source text is
vendored, and no literature novelty claim is made.

## The hereditary outdegree-radius theorem

Theorem 1.3 assumes that every nonempty induced subgraph has a Seymour
vertex, with both first and exact second neighborhoods internal to that
subgraph. For every root v of the original finite oriented graph, it gives
a Seymour vertex w of the original graph at directed distance at most
the original outdegree of v. The formal statement uses an actual walk
of exact length k with k at most that outdegree. It includes zero walks,
zero outdegree and the vacuous empty carrier, in every universe.

The formal version omits a separate orientation assumption: the hereditary
premise already excludes loops and reciprocal edges on singleton and two-point
subsets. The construction only needs the initial boundary cardinality to be
at most the root outdegree.

Section 4 starts from T={v}. Write b(T) for the cardinality of the
outgoing boundary of T. Choose a Seymour vertex x of the induced graph
on T. If x is globally bad, put P=N1(x) outside T and Q=N2(x) outside T.
Induced first neighbors are exactly the global first neighbors inside T;
induced exact second neighbors inject into the global exact second
neighbors inside T. Splitting the global neighborhood cardinalities,
local goodness and global badness imply |Q|<|P|. Every edge from P to
outside T union P ends in Q. Thus adjoining P strictly decreases b(T).
After i enlargements all vertices of T have actual root walks of length
at most i, and i+b(T) is at most the original root outdegree. Induction
on b(T) terminates at a globally good selected vertex, including when
the boundary is empty.

The proof is due to Sadhukhan and Sen. Their discussion after Theorem 1.3
credits Daniel Felix's [MathOverflow answer no. 509817](https://mathoverflow.net/a/509817), “Seymour's second
neighborhood conjecture for infinite graphs,” for the argument in a
related context, and Proposition 4 of A. Espuny Díaz, A. Girão,
B. Granet and G. Kronenberg, “Seymour's second neighbourhood conjecture:
random graphs and reductions,” Random Structures & Algorithms 66(1),
e21251, DOI 10.1002/rsa.21251, for a related shrinking-boundary
construction. These are the cited antecedents of the published proof.

The reusable formal proof is
`D5.S3.Combinatorics.Graph.SeymourSharpness.hereditary_location` in
`D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation.lean`.
This formalization neither
proves the hereditary existence premise nor imports a proof of ordinary
Seymour existence. It makes no new mathematical novelty claim and does
not resolve the sharper radius conjecture. The conditional theorem
requires no minimum-root, composition, balance or connectivity assumption.

## A uniform-deficit quantitative extension

Let c be a natural number. If every globally bad vertex x satisfies
secondDegree(x)+c<=outDegree(x), the same induced/full-neighborhood
comparison gives |Q|+c<=|P| at each enlargement. The new outgoing
boundary therefore has cardinality at most the old cardinality minus c.
Global badness also gives strict boundary descent independently of c.
The weighted invariant is c*i+b(T)<=outDegree(v), yielding an actual
walk of exact length k to a globally good vertex with
c*k<=outDegree(v). All degrees and walks here use the original relation.
This includes c=0: strict boundary descent still terminates, while the
weighted inequality then imposes no restriction on k.

The common construction is in
`D5/S3/Combinatorics/Graph/SeymourSharpness/GapLocation.lean`;
`hereditary_location` is its c=1 consequence with its original statement.
The quantitative extension is repository-derived, not attributed as a
statement of the paper and not a literature novelty claim. It neither
resolves Conjecture 1.4 or 1.6 nor proves ordinary Seymour existence.
For r>0, the sharpness family's vertices in blocks before r have deficit
one. Those vertices rule out the global deficit-three premise, so the
family does not justify a general c=3 application.
