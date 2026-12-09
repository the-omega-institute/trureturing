---
slug: thawinrak-2026-magic-positivity
bibkey: thawinrak2026preorderfilter
doi: 10.48550/arXiv.2612.13314
url: https://arxiv.org/abs/2612.13314v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result
---

# Magic positivity for bipartite sums containing the all-ones vector

## Problem

Warut Thawinrak asks whether, for every finite bipartite graph $G$ whose
unit-weight Minkowski sum contains the all-ones vector, all positive integral
weights give a magic-positive polytope. The summands are the convex hulls of
zero and the coordinate unit vectors in the left neighborhoods. The magic
coefficients are the coordinates of the Ehrhart polynomial in the basis
$t^i(1+t)^{d-i}$, where $d$ is the affine dimension.
[Conjecture 6.1](https://arxiv.org/html/2612.13314v1#S6.Thmlemma1) · [Preregistration #42022](https://github.com/the-omega-institute/trureturing/issues/42022)

## Motivation

Theorem 1 proves magic positivity of $Q_\tau(\mathbf{1},\mathbf{v})$ for
every preorder $\tau$ on $[n]$, with each principal-filter weight $u_j$ fixed
at one and a nonnegative integer weight $v_J$ for each nonempty order filter
$J$ in the second sum of Equation (3). Corollary 1.3 proves that for every
bipartite graph $G$ with $m$ left and $n$ right vertices and every
$\mathbf{y}\in\mathbb{Z}_{\geq 0}^m$, the sum $P_G(\mathbf{y})+[0,1]^n$
is magic positive and its $h^*$-polynomial is real-rooted with log-concave
and unimodal coefficients. Conjecture 6.1 asks whether membership of the
all-ones vector in the baseline sum suffices for general positive integral
weights.
[Theorem 1](https://arxiv.org/html/2612.13314v1#Thmtheorem1) · [Corollary 1.3](https://arxiv.org/html/2612.13314v1#Thmtheorem1.Thmcorollary3)

## Gap

The preregistration identifies no earlier settlement in its bounded literature
search. Avila–Ferroni–Morales' skew example uses extra positive lower bounds
on prefix sums. Li's Snapper-class examples concern a different saturation
property. [Avila–Ferroni–Morales v2](https://arxiv.org/pdf/2603.19194v2#page=31) · [Li v1](https://arxiv.org/pdf/2609.24917v1#page=29)

## Route

The six neighborhoods are $\{1,2,4\},\{1,2\},\{3,4\},\{2,4\},\{1,5\},\{3,5,6\}$
with all weights equal to one. The diagonal realizes the all-ones vector.
Zero and the six coordinate unit vectors establish dimension six.

A lattice point of any dilate satisfies the capacity inequalities on subsets
of right coordinates. Conversely, clone each right coordinate according to
its demand and each left vertex according to its capacity. The inequalities
give Hall's condition on the clones. An injective matching gives integer
allocations in the actual scaled simplices. For the six-row graph, each
right-coordinate inequality follows from at most two of the listed
inequalities. Fix coordinates 1, 2, 4 and 6 to count the remaining two as
integer pairs with separate upper bounds and an upper bound on their sum.
The count is a triangular number with two translated triangles removed and
their intersection added back.

The counts at $t=0,\ldots,6$ are
$1,354,6585,46546,202805,660416,1770069$.
On the degree-six magic basis, the linear functional with weights
$(-1851,4923,-7855,7680,-4545,1501,-213)/60$ on these evaluations
extracts the coefficient of $t^5(1+t)$. It gives $-1/6$.

## Falsifier

The graph must satisfy the baseline membership premise and the seven
evaluations must count lattice points of its actual Minkowski sum. The
right-coordinate Hall criterion and the cardinality equivalence establish
these properties directly.

## Evidence

The Lean result refutes the assertion by applying the matching, cardinality
and interpolation arguments to the six-row graph. Its axioms are
`Classical.choice`, `Quot.sound` and `propext`.
[Lean source](../D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.lean) · [Scribe source](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.scribe.cs) · [Literature note](../Library/Convexity/thawinrak2026preorderfilter.md)

## Triage

Tier 1 external named conjecture with admission basis `open-problem-resolution`.
The real-rootedness question in Conjecture 6.3 remains open here. For this
witness, the Ehrhart numerator is
$1+347z+4128z^2+7850z^3+2913z^4+141z^5$.
Exact evaluations have alternating signs at
$-20,-5,-2,-1/8,-1/14,0$, giving five distinct negative roots.
[Conjecture 6.3](https://arxiv.org/html/2612.13314v1#S6.Thmlemma3)

## ASSUMED-UNVERIFIED

The minimum affine dimension and the minimum edge count among counterexamples
to Conjecture 6.1 remain undetermined here. The preregistration's literature
search leaves open whether an earlier refutation exists outside the sources it
checked.
