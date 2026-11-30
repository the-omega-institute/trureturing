---
slug: kmv-q50-finite-field-graph-isomorphism
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_graph_reduction
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.forwardWork_bound
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_incidence_reduction
---

# Question 50 on finite-field evolution algebra isomorphism

## Problem

The finite-field interrogative in Question 50, §2.2.9 of *Evolution
algebras: a survey of results and a list of open problems*, asks the
following. [Question 50](https://arxiv.org/html/2610.22248v1#Thmquestion50)

> What is the complexity of the isomorphism problem for perfect evolution algebras over finite fields relative to graph isomorphism?

The fixed-field result concerns each fixed finite field $\mathbb F_q$.
Inputs are dense invertible structure matrices of arbitrary finite
dimension in supplied natural bases. Isomorphism means existence of an
$\mathbb F_q$-linear bijection preserving multiplication. The comparison
problem is finite simple graph isomorphism with dense Boolean adjacency
matrices.

## Motivation

Perfectness makes the basis squares linearly independent. An algebra
isomorphism acts by a basis permutation and nonzero scalings. A simple
graph encoding must retain the coefficient equations for those scalings,
including which entries vanish.

## Gap

Costoya, Ligouras, Tocino and Viruel give the abstract graph-to-algebra
construction, its regularity and its isomorphism criterion. The repository
gives a dense enumeration and counts for that direction and encodes the
fixed-field algebra inputs as simple graphs. [Incidence construction](../Library/QuadraticForms/costoya2022regular.md)

When a compact description of the field is part of the input, a uniform
polynomial-time reduction to graph isomorphism is open here. The forward
encoding has $n(q-1)$ original vertices for dimension $n$. This can grow
exponentially in the bit length of the field description even at fixed
positive dimension.

## Route

In the forward construction, each basis index is paired with each
nonzero field element. One relation multiplies the unit coordinate by a
generator chosen once for the field and used in every dimension. The
second relation records the nonzero values $c_{ji}a^2$ for source
$(i,a)$. Preservation of these relations is equivalent to the monomial
isomorphism equations. Internal vertices and attached leaves encode
the ordered endpoints and colors in a simple graph.

In the reverse construction, enumerate the edges from the dense
adjacency matrix and use one basis index per vertex and per edge.
The output has identity diagonal blocks and the vertex-edge incidence
block above the diagonal. Its determinant is one.

## Falsifier

A valid input pair whose isomorphism answer changes under either
construction would refute its correctness theorem. An input exceeding a
stated vertex, candidate-and-cell, or scan-and-cell bound would refute the
corresponding count theorem.

## Evidence

Lean verifies isomorphism preservation and reflection for both dense
outputs and invertibility of the reverse outputs. In the forward
direction, with $u=q-1$, $p=nu$ and $N$ output vertices, the count combines
$p+4p^2$ core candidates and $N^2$ Boolean cells. The vertex bound is
$N\le 35u(n^2+1)$ and the combined count is bounded by
$(u+4u^2)(n^2+1)+(35u(n^2+1))^2$. In the reverse direction, for $n$ vertices
and $e$ edges, the scan of $n^2$ endpoint pairs and the $(n+e)^2$ output
cells sum to at most $n^2+(n+n^2)^2$. [Blueprint](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.md) ·
[Lean source](../D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.lean) ·
[Merged proof #36220](https://github.com/the-omega-institute/trureturing/pull/36220) ·
[Dev push CI](https://github.com/the-omega-institute/trureturing/actions/runs/46336094615)

## Triage

- **Verified.** The Lean theorems give correctness of the two dense
  reductions and the stated bounds on enumeration and output counts.
- **Fixed-field complexity.** Under standard bit-time analysis, these
  constructions give polynomial-time many-one reductions in both
  directions for each fixed field. Field operations and equality use
  fixed tables, and indices and descriptions use $O(\log(n+2))$ bits.
  Even sequential access to the dense inputs and enumerated lists incurs
  only polynomial overhead. A machine-checked bound for serialized
  running time remains open.
- **Open.** The variable-field comparison remains open for compact field
  descriptions supplied with the input.

## ASSUMED-UNVERIFIED

Publication priority for the fixed-field forward reduction remains
unverified beyond the bounded literature search. [Preregistration #36189](https://github.com/the-omega-institute/trureturing/issues/36189)
