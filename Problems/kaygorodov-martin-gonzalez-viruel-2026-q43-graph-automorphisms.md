---
slug: kaygorodov-martin-gonzalez-viruel-2026-q43-graph-automorphisms
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionAutomorphismControl.automorphism_monomial
  - D5/S3/FiniteGroups/SuccessorQuotient.relationAut
---

# Graph automorphisms of paired m-ary evolution algebras

## Problem

The second interrogative of Survey Question 43 asks, “Which results on graphs,
automorphism group schemes and universality extend?” Consider the branch in
which $K$ is any field, $m\ge2$, and $\Gamma$ is a finite nonempty strongly
connected loopless digraph. Does the paired algebra with basis $e_v,f_v$ and
constant products
$e_v^{[m]}=e_v+f_v+\sum_{v\to w}e_w$ and $f_v^{[m]}=e_v$ give a simple perfect
algebra with full field-valued automorphism group
$\mu_{m-1}(K)\times\operatorname{Aut}(\Gamma)$ under the scalar and graph
actions? Every nonconstant basis tuple has zero product. Here $\mu_{m-1}(K)$
consists of the units whose $(m-1)$st power is one.
[Survey Question 43](https://arxiv.org/html/2610.22248v1#Thmquestion43)

## Motivation

In binary perfect evolution algebras the natural basis yields a directed
support graph, and monomial automorphisms produce a map to its permutation
group. Elduque and Labra describe the diagonal group and the group-scheme
sequence in Theorems 2.7 and 3.2. This paired construction asks for an exact,
split field-valued formula in arbitrary arity and characteristic.
[Elduque–Labra](https://arxiv.org/abs/1902.02191)

## Gap

In arity $m$, preserving a mixed product yields an $m$-fold zero relation
among entries in each row of an automorphism matrix. Recovering a rowwise
restriction needs the independence of constant products and the ability to
repeat a basis vector in the extra slots. The graph construction also needs
a support pattern whose permutations lift, and whose edge equations force a
single scalar. Over a general commutative $K$-algebra, nonzero entries can be
zero divisors, and permutation data must allow idempotent decompositions.

## Route

The linear map taking the natural basis to the constant products sends
$(x,y)$ to $((I+N)x+y,x)$, where $(Nx)_w=\sum_{v\to w}x_v$. Its inverse sends
$(u,v)$ to $(v,u-(I+N)v)$. This proves perfectness. A nonzero ideal element, put
in one slot with all other slots filled by a selected basis vector, produces
a nonzero multiple of one constant product. The partner edges and paths in
$\Gamma$ propagate this to every constant product, proving simplicity.

For a field-valued automorphism, a row with two nonzero entries would give
a nonzero coefficient of an independent constant product in the image of a
mixed product. Invertibility gives exactly one nonzero entry per row and
column. Comparing coefficients shows that its permutation preserves the
support of the constant products. Loops detect the first copy and the
matching identifies the partner of each vertex. The loop identity
$a_v^m=a_v$ and the edge equations identify every scale with one root
$\zeta$. The inverse construction acts by $e_v\mapsto\zeta e_{\sigma(v)}$
and $f_v\mapsto\zeta f_{\sigma(v)}$ and preserves the product on every tuple.

## Falsifier

A graph and field satisfying the hypotheses would falsify the assertion if
a nonzero proper absorbing subspace existed, a displayed scalar-permutation
map failed to preserve a product, or a product-preserving linear equivalence
had no unique expression of that form.

## Evidence

The Lean construction proves the mixed and constant product laws, perfectness
and simplicity. The returned multiplicative equivalence includes its action
on arbitrary coordinates and on the natural basis in its type. The Blueprint
derives symmetry by reindexing the finite product in each coordinate.
[Lean source](../D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.lean) ·
[Statement and proof outline](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.md) ·
[Issue #35787](https://github.com/the-omega-institute/trureturing/issues/35787)

Four-slot source registration remains incomplete.
[Registration issue #35803](https://github.com/the-omega-institute/trureturing/issues/35803)

## Triage

Theorem-level result for the full group of base-field points of this
construction. Its graph-permutation quotient and central root-of-unity
factor are explicit. The functor of points over arbitrary commutative
$K$-algebras, including nonreduced algebras, and the universality claims
require separate results.

## ASSUMED-UNVERIFIED

The binary literature supplies the graph and group-scheme precedent.
Publication priority for the uniform paired construction in arbitrary arity
remains unverified.
