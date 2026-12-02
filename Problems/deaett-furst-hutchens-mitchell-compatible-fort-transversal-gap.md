---
slug: deaett-furst-hutchens-mitchell-compatible-fort-transversal-gap
bibkey: deaett2026matroid
doi: 10.48550/arXiv.2611.01102
url: https://arxiv.org/abs/2611.01102v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.strict_gap
---

# A strict gap between maximum nullity and compatible-fort transversals

## Problem

Does there exist a finite simple graph G with N(G) < T(G)? Section 5
recalls this question and attributes it to Question 3.05 of Furst,
Hutchens, Mitchell and Zhang.
[Section 5](https://arxiv.org/html/2611.01102v1#S5.p22)
[Earlier article](https://doi.org/10.1007/s00373-025-02919-4)

## Motivation

N(G) maximizes the nullity over real matrices whose ordered off-diagonal
entries have exact graph support. T(G) maximizes the minimum hitting-set
size among compatible collections of forts. A separation measures what can
be obtained from the compatibility axiom alone.

## Gap

Example 5.10 concerns a nonrepresentable maximizing collection. A strict
gap requires an upper bound on nullity for every allowed real matrix and
a larger lower bound for a particular compatible collection.
[Example 5.10](https://arxiv.org/html/2611.01102v1#S5.Thmthm10)

## Route

Take the bipartite binary dot-product graph on seven nonzero triple
points and ten lines. The ten line labels are the seven nonzero triples
and one extra copy of each coordinate unit triple. Use the nonzero
supports of its eleven-dimensional binary adjacency kernel. The parity
condition proves the fort property, and vector subtraction proves
compatibility. Coordinate restriction to any hitting set is injective on
the kernel, so its size is at least eleven.

For real pattern matrices, the block from the seven original line rows
to the point columns has rank at least four. In rank at most three, the
three unit columns would determine each column via the unit rows.
The three pair rows would transfer the zero equations from the
two-coordinate columns to the corresponding pairs of column seven.
The resulting equations force a prescribed nonzero term to vanish in
characteristic zero. The three unit point rows and extra line columns
add an invertible diagonal block below a zero block. Hence every real
matrix with the prescribed pattern has rank at least seven.

Barioli et al., Example 4.3 (p. 133), give real minimum rank four for
the original seven-by-seven Fano complement pattern. Proposition 4.2
(pp. 132–133) gives the one-entry pivot rule over any field. In the
selected submatrix, deleting the three copied-line columns and their
respective pivot rows recovers the original block.
This work supplies the explicit seventeen-vertex bipartite construction
and its Lean proof, including an internal proof of the required rank
bounds.
[Barioli et al.](https://doi.org/10.13001/1081-3810.1300)
[Attribution and comparison](https://github.com/the-omega-institute/trureturing/issues/36268#issuecomment-7269794306)

For a separate fourteen-vertex witness, use the original Fano complement
cross pattern and complete each part to a clique. The resulting graph is
the ordinary complement of the Heawood graph. Theorem 3.1 (pp. 130–131)
and Example 4.3 give real minimum rank four. The lower bound applies to
every real exact-pattern matrix by taking its cross submatrix, and the
symmetric completion attains rank four. Hence N(G) = 10.

The cross pattern has rank three over an infinite characteristic-two
field, for instance the rational function field over the binary field.
The dot-product factorization gives rank at most three, and the unit
labels give a three-by-three identity minor. Remark 3.2 (p. 131) gives a
symmetric completion of the same rank, with nullity eleven. Nonzero
kernel supports are forts. For two distinct supports, subtract a scalar
multiple that cancels a chosen common coordinate to get a nonzero kernel
vector with support inside their union minus that coordinate. A hitting
set gives an injective coordinate restriction of the kernel, and eleven
independent coordinate evaluations form a basis of its dual. Thus this
collection has transversal number eleven. Starting with only the three
coordinate unit points white, the three opposite coordinate lines each
force their corresponding point. The comparison T(G) ≤ Z(G) therefore
gives N(G) = 10 < T(G) = Z(G) = 11. This consequence follows from the
published rank results and the fort comparison.
[Barioli et al.](https://doi.org/10.13001/1081-3810.1300)
[Fort comparison](https://arxiv.org/html/2611.01102v1#S5.p22)

## Falsifier

For the seventeen-vertex bipartite binary dot-product graph
`BinaryDotProductGap.graph`, a real exact-pattern matrix of rank at most
six or a set of at most ten vertices meeting every nonzero binary
adjacency-kernel support would disprove one of the two bounds.

## Evidence

The declaration
D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.strict_gap
quantifies over all hitting sets of one compatible fort collection and
all real exact-pattern matrices of its graph. The original conditions
on ordered entries and the arbitrary diagonal are retained.
The source module is `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.lean`.
[Graph construction](https://github.com/the-omega-institute/trureturing/issues/36268#issuecomment-7269428619)

## Triage

The seventeen-vertex Lean proof gives binary adjacency rank six and
binary nullity eleven. Every hitting set of the displayed compatible
kernel-support collection has at least eleven vertices. Every real
exact-pattern matrix has rank at least seven and nullity at most ten.
These give N(G) ≤ 10 < 11 ≤ T(G). Exact values for N(G), T(G), and Z(G)
on the bipartite graph are outside the Lean result. The fourteen-vertex
calculation is a literature consequence recorded above.

The proof shape is `content` and the admission basis is `escape-witness`
for the explicit bipartite construction and its kernel proof. The
published question has the broad existential scope stated above, and
its existence assertion follows from the earlier rank results and the
fort comparison.

## ASSUMED-UNVERIFIED

The bounded literature screen recorded in the attribution comment found
no explicit statement of the strict fort inequality for either graph.
Publication priority for an explicit statement remains unverified.
