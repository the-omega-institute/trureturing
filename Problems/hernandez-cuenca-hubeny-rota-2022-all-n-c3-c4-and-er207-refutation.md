---
slug: hernandez-cuenca-hubeny-rota-2022-all-n-c3-c4-and-er207-refutation
bibkey: hernandezcuenca2022hec
doi: 10.1007/JHEP09(2022)190
url: https://arxiv.org/abs/2204.00075v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result
---

# Tree topology at every party count from six onward and the second open ray

## Problem

In [Section 6.2 of Hernández-Cuenca, Hubeny and Rota](https://arxiv.org/abs/2204.00075v1),
(C3) asks for a tree model of each nowhere-zero holographic extreme ray.
(C4) asks for a tree with the same min-cut subspace as a given graph with
its realizable min-cut structure. The subspace is the real span of the
entropy vectors obtained by varying capacities while fixing positive
support and every minimizing cut, including ties.

[He, Hubeny and Rota](https://doi.org/10.1007/JHEP06(2025)055)
leave open whether six-party ray #207 admits a tree realization.
Their graph has twice the primitive coordinates in the entropy table.
The closed proposition `claim` allows a forest realization of the primitive
vector or a party count at least six where either conjecture holds.

A graph has arbitrary finite size, symmetric nonnegative real capacities
and a surjective labeling of its boundary by the parties and a purifier.
Labels may repeat. Purity extends the physical coordinates to coalitions
containing the purifier by complementation. Empty and full cuts have
value zero. Restriction inverts this linear extension, preserving
extremality. A forest of positive edges can be extended to a spanning
tree by zero edges without changing any cut cost.

## Motivation

A counterexample at six parties leaves the fixed-party assertions for
larger cones undecided. Extending the obstruction requires preserving
both extremality and strict positivity on all nonempty proper coalitions.

## Gap

The [earlier settlement](hernandez-cuenca-hubeny-rota-2022-c3-tree-topology-refutation.md)
proved the obstruction for #111 and reported a computation for #207.
Its six-party theorem alone supplies neither the second certificate
nor the two parity families. See [issue #35479](https://github.com/the-omega-institute/trureturing/issues/35479).

## Route

For #207, inclusion-minimal cut sides assign a Boolean signature to
each vertex. Tight cut inequalities restrict adjacent signatures.
The certificate bounds which boundary colors can be reached in a bulk
component. These bounds force a simple path in a putative forest to
extend beyond the number of vertices. Doubling a primitive realization
would give the excluded integer realization with the same support.

Use #111 at six parties and separate the two E vertices at seven.
A unique boundary vertex becomes a bulk vertex with three new leaves,
each charged the former singleton entropy. Minimizing over its side
gives the majority formula. Tight subadditivity equations preserve
rigidity of decompositions, and merging the leaves recovers the old
vector. The induction uses the last color. The general construction
also handles any uniquely represented color of positive singleton entropy.

For a second weighting in the same cell, a common finite bound on
edge ratios and strict cut slack ratios makes the difference from a
scaled first weighting a graph with all the old minimizing cuts.
Extremality therefore puts the whole cell on one line. A tree cell
spanning that line would contain a nonzero vector on the positive
ray, giving the forbidden realization by rescaling.

## Falsifier

A forest for primitive #207, or a single party count at least six
satisfying either universal conjecture, would witness `claim`.
The argument needs the complete minimizer sets for the slack comparison
and the full holographic decomposition predicate for extremality.

## Evidence

`D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result`
has type `¬ claim`. The primitive resolution, forest obstruction and
fixed-party theorems are in the imported Lean modules.

## Triage

`theorem`. This extends the settlement associated with #35479.

- `proof_shape: content`
- `admission_basis: escape-witness`
- `escape_witness` uses the first change of coverage on a path to
  extend it without backtracking. For the family, coarsening would
  turn any proposed tree into a tree for one of the two seeds.

### What the settlement shows

- [proved: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result]
  The primitive ray has no finite forest model. At every party count
  from six onward, both (C3) and the S-cell span assertion (C4) fail.
- [open] This argument does not settle (C1) or (C2).

## ASSUMED-UNVERIFIED

Literature coverage is limited to the cited papers and issue. The
identification of the published coordinates uses the tables in
[arXiv:2412.15364v3](https://arxiv.org/abs/2412.15364v3).
