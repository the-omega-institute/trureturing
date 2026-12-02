---
slug: hernandez-cuenca-hubeny-rota-2022-c3-tree-topology-refutation
bibkey: hernandezcuenca2022hec
doi: 10.1007/JHEP09(2022)190
url: https://arxiv.org/abs/2204.00075v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result
---

# Hernández-Cuenca–Hubeny–Rota Conjecture (C3) on tree topology

## Problem

Sergio Hernández-Cuenca, Veronika E. Hubeny, and Massimiliano Rota state
Conjecture (C3) in Section 6.2 of *The holographic entropy cone from
marginal independence*, JHEP 09 (2022) 190 (arXiv:2204.00075v1,
TeX label `con:c3`).

> For any $\mathsf{N}^*$, every (nowhere-zero) extreme ray of the
> $\mathrm{HEC}_{\mathsf{N}^*}$ is realizable by a graph model with tree topology.

In the Lean `claim`, the number of parties is arbitrary and positive.
The purifier is one additional color. Each model has a finite vertex
set, symmetric nonnegative real weights and a partial boundary labeling
that covers all colors. Repeated boundary labels are allowed at arbitrary
finite multiplicity. The entropy of a coalition is the minimum cut
capacity among sides that contain exactly its boundary colors. A
nowhere-zero vector is positive on every proper nonempty coalition.
The tree realization would have the same entropy vector on all
coalitions. Its topology is a tree on the full vertex set that
contains every positive-weight edge and may contain zero-weight
edges. The sole settling theorem is `result : ¬ claim`.
[Source, Section 6.2](https://arxiv.org/abs/2204.00075v1)

Purity extends the paper's coordinates on nonempty subsets of the
$N$ parties to complementary coalitions containing the purifier.
The empty and full coalitions have entropy zero. This linear extension
has coordinate restriction as its inverse and preserves extreme rays.
A missing color gives its singleton entropy zero. If a graph has a
missing color, adding an isolated vertex of that color preserves all
cut minima. As in the source's vanishing-weight convention, dropping
zero-weight edges preserves cut capacities. A tree with any
zero-weight edges consequently has acyclic positive support and falls
within the forest obstruction.
[Source, Sections 2.3 and 3.4](https://arxiv.org/abs/2204.00075v1)

## Motivation

Tree realizations would give a route from holographic extreme rays to
fine-grainings as simple trees, and from those fine-grainings to
extreme rays of subadditivity cones. He, Hubeny and Rota exhibit
six-party holographic rays #111 and #207 with a cycle among bulk
vertices even after splitting their boundary vertices. They ask
whether alternate graphs can realize either ray with tree topology.
[Six-party source, graph-model table and discussion](https://arxiv.org/abs/2412.15364v3)

## Gap

Issue #35479 preregisters this conjecture as a core problem in holographic
entropy. Its scoped check covers the 2022 conjecture, the 2025 enumeration
that leaves tree realizability of #111 and #207 open, and the 2025
characterization for simple trees with one boundary vertex per color.
The issue reports searches for the title, conjecture label, numbered
rays and bulk-cycle terminology, with conclusion
`not-found-in-searched-scope`.
The bibliographic identifiers above come from the arXiv and journal records.
[#35479](https://github.com/the-omega-institute/trureturing/issues/35479)
[Simple-tree characterization](https://arxiv.org/abs/2512.24490v1)

## Route

The published graph with four bulk vertices realizes #111. Tight
subadditivity equations for this vector determine all 63 entropy
coordinates up to an overall scalar. They are tight on both summands
of a decomposition into graph entropy vectors. Their coefficients
prove extremality in the subadditivity cone and hence in the holographic
entropy cone.

For each coalition $X$, take the inclusion-minimal minimum cut side
$W_X$. The sides are nested under coalition inclusion and disjoint
for disjoint coalitions. The full-coalition side contains every $W_X$
and has zero cut capacity, so it contains every vertex needed in
the obstruction. All vertices in $W_{\{p\}}$ have the signature of
color $p$. Vanishing pairwise mutual informations forbid positive
edges between distinct singleton sides. On the remaining vertices
of the full-coalition side, the membership bits of $W_X$ form a
signature. Tight submodularity and monogamy of mutual information
give clauses for these signatures. Tight submodularity and
posimodularity restrict their positive edges to singleton sides.

Write $g(X)=\sum_{p\in X}S(\{p\})-S(X)$. A component $H$ of the bulk
part of $W_X$ must touch a set $L$ of included singleton colors with
$g(L)>0$. Removing $H$ strictly raises the cut cost by minimality of
$W_X$. The same cost difference, with its sign reversed, improves
the cut for $L$ over the union of its singleton sides. The bound
$U(q,X)$ contains the included colors touching the part of the
$X$-side component reachable from a vertex of signature $q$ within a
rooted subtree. The finite certificate checks the direct color
contacts and considers every parent–child signature pair. If a
coalition contains the child and excludes the parent, its component
is sealed in the child subtree and its bound must have positive gain.
For pairs that pass this test, the certificate checks the inclusion
of the child bound in the parent bound for every coalition containing
both. It gives a coalition with $g(U(q,X))=0$ for each candidate
root. Start a path at any bulk vertex with its root obstruction.
Positive gain forces a touching color missing from that vertex's
bound. Along the path to the contact, the first edge where the
color enters the bound supplies a new sealed coalition at the
far endpoint. That coalition excludes the preceding vertex,
so acyclicity lets the next extension avoid all earlier vertices.
Iteration would give paths of unbounded length in a finite graph.

## Falsifier

The counterexample requires the graph realization of the stated #111
coordinates, strict positivity on all 63 bipartitions, and extremality
among graph entropy vectors. The obstruction depends on the Boolean
clauses for the canonical cuts, completeness of signature enumeration,
validity of the profile inclusions for every pair that passes the
sealing test, and a root obstruction for each signature. Acyclicity
applies these conditions to an arbitrary finite bulk component,
including any number of copies of a signature or color. The
obstruction covers every graph whose positive support is a forest.

## Evidence

The independently run integer checker `verify_unbounded_tree.py`
enumerates the signatures, reconstructs the allowed edges, checks
the bounds against every allowed directed edge, and independently
checks the cut data and active subadditivity rank. Its retained
receipts in the sibling computation lane are
`unbounded_tree_check.json` and the two per-ray certificates.
`D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result` has closed type `¬ claim`.
The pinned Lean 4.35.0 build reported zero errors and zero warnings.
The axiom closure is exactly {propext, Classical.choice, Quot.sound}.
The proof uses no `sorry`, `native_decide`, or custom axioms.

## Triage

`theorem`. This settles Tier 3 issue #35479 by refuting Conjecture (C3)
and, via (C4) ⇒ (C3), Conjecture (C4) of arXiv:2204.00075.

- `proof_shape: content`
- `admission_basis: escape-witness`
- `escape_witness` uses `touches_positive` to force a touching color
  outside the certified coverage bound. The first edge where that
  color enters the bound supplies a new coalition that excludes the
  preceding vertex. Acyclicity permits the simple path to extend
  again. Induction gives a path with more than `G.numVerts` vertices
  using the coverage certificate over an exhaustive table of 415
  candidate bulk signatures (which contains all 357 signatures
  satisfying the full tight-MMI predicate, plus 58 proper-union
  candidates that are also excluded).

### What the settlement shows

- [proved: D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result]
  Ray #111 is a nowhere-zero holographic extreme ray and has no
  realization whose positive support is a finite forest. Lean
  verifies an exhaustive superset of 415 candidate bulk signatures
  (covering all 357 full-MMI admissible signatures plus 58 proper-union
  candidates) and excludes every candidate at the root. The source
  states (C4) ⇒ (C3). The graph of #111 has a one-dimensional min-cut
  subspace by the source's extremality corollary (TeX label `cor:ext`).
  A tree with the same min-cut subspace would realize a nonzero
  nonnegative vector on that line and rescale to #111. Thus the same
  counterexample refutes (C4).
  [Source, Section 6.2](https://arxiv.org/abs/2204.00075v1)
- [computed] Independently, the exact checker counts 4,656 allowed
  undirected edges, including terminal adjacencies, for ray #111.
- [computed] The same unrestricted obstruction applies to #207.
  Its exhaustive candidate table has 413 candidate bulk signatures
  (under proper-union tight-MMI clauses) and 4,144 allowed undirected
  edges with zero eligible roots. The integer checker validates both
  rays and independently recovers active subadditivity rank 62 modulo
  101.
- [computed] Both rays are limits of finite tree entropy vectors
  with repeated boundary labels. Cut a weight-one edge of the bulk
  cycle, connect $m$ copies cyclically along that edge, then delete
  one of its lifts. The cyclic cover has exactly $m$ times the base
  cut values. For the upper bound, lift a minimizing cut. For the
  lower bound, the fraction of selected vertices in each fiber
  gives a threshold cut on the base graph. Integrating the threshold
  cut capacities bounds every cover cut from below. Deleting one
  lift changes any minimum by at most one unit. After rescaling by
  $1/m$ for #111 and $1/(2m)$ for #207, the errors across all 63
  coordinates are at most $1/m$ and $1/(2m)$, respectively. The
  obstruction to exact realization therefore proves that the
  six-party repeated-label tree entropy cone is non-closed. Every
  continuous linear inequality valid on that cone is valid at
  both limit rays.
- [open] Conjecture (C2) asks whether every holographic extreme ray
  is a color-projection of a holographic extreme ray of a finite
  subadditivity cone. It allows unrestricted graph topology, and
  #111 and #207 are themselves holographic subadditivity extreme
  rays. Conjecture (C1) asks whether each holographic extreme ray
  has a minimally degenerate fine-graining whose min-cut subspace
  equals its nowhere-zero pattern of marginal independence. The
  route through (C4) and (C3) to (C2) fails. The two weaker universal
  conjectures remain open in the searched scope.
  [Source, Section 6.2](https://arxiv.org/abs/2204.00075v1)

## ASSUMED-UNVERIFIED

The literature status is limited to the search scope recorded in
#35479. The #207 obstruction and the cyclic-cover argument belong to
the independent computation and its accompanying mathematical proof.
