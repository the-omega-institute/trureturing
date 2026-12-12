---
slug: jiang-liu-wang-2026-nonabelian-cayley-six-transfer
bibkey: jiangliuwang2026orientedcayley
doi: 10.48550/arXiv.2612.14991
url: https://arxiv.org/abs/2612.14991v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.result
---

# Multiple state transfer on six vertices of an oriented nonabelian Cayley graph

## Problem

Ming Jiang, Xiaogang Liu and Jing Wang, *Perfect state transfer in oriented
abelian Cayley graphs*, arXiv:2612.14991v1, §7(ii), “Transfer subsets of larger
size,” ask the following question.

> A natural question that arises is whether oriented Cayley graphs over non-abelian groups can admit MST on a transfer set of size greater than 4.

[Published question](https://arxiv.org/html/2612.14991v1#S7.I1.ix2.p1.1)

Let a finite group G have an oriented connection set C, disjoint from
its inverse, and put an arc x → xh for each h in C. The existence claim
requires G nonabelian and a vertex set W of cardinality greater than four
such that for every ordered pair of distinct u, v in W there exists t > 0
with exp(tA)eᵤ = ±eᵥ. In the construction C generates G and the underlying
graph is connected.
[Skew adjacency and PST](https://arxiv.org/html/2612.14991v1#S1.p4.1) ·
[MST definition](https://arxiv.org/html/2612.14991v1#S1.p5.1) ·
[Preregistered target](https://github.com/the-omega-institute/trureturing/issues/42644)

## Motivation

The question asks whether the abelian bound of four persists on general
oriented Cayley graphs. A permutation with a six-cycle at a single time
provides the ordered transfers through positive multiples of that time.
[Source discussion](https://arxiv.org/html/2612.14991v1#S7.I1.ix2.p1.1)

## Gap

The preregistration records a bounded arXiv and all-state GitHub search by
source identifier, title and multiple-transfer terms. The related bound
of Chan, Pantangi, Razafimahatratra and Sin treats normal oriented Cayley
graphs on finite solvable groups and uses conjugacy closure of the
connections.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/42644) ·
[Related result](https://arxiv.org/html/2510.09873v2#S4.Thmtheorem1)

## Route

Let Q be the quotient of Q₈³ by the subgroup of central sign triples of
product +1. Take the 27 images of axis triples, with each coordinate
independently drawn from {i,j,k}. Let z be the image of the central
negative unit in the first coordinate. The signed connection element
squares to 54([z] − 1). On the +1 sector of the row permutation for z the
skew adjacency vanishes. On its −1 sector the square is −108. At
τ = π/(6√3) the exponential is the row permutation for z.

Let D = F₂² × F₃³ and b = (1,0,0). The vectors a_w for w = (0,0), (0,1),
(1,0), (1,1) are (0,1,0), (0,0,1), (0,1,1), (0,1,2). For each h and w in
F₂² the two connections are (h, (−1)^(h·w) d) for d = a_w or b − a_w.
Four binary Walsh sums reduce the exponential to two cubic shifts with
total displacement b in each block. In the paper’s row-source
convention the resulting column displacement at τ is (0, −b).
[Translation convention](https://arxiv.org/html/2612.14991v1#S2.Ex7) ·
[Signed translation sum, (2.2)](https://arxiv.org/html/2612.14991v1#S2.E2)

In the Cartesian product the 27 and 32 connections occupy the two
coordinate axes. The lifted skew matrices commute. Their exponentials
give the row permutation with its unit at (x,xg), where g = (z,(0,b))
has order six. Thus columns move from x to xg⁻¹ at τ. From gⁱ to gʲ,
take n to be the residue of i − j modulo six in {1,2,3,4,5} and use
time nτ.

## Falsifier

A collision in the indexed connections, an inverse overlap, failure to
generate a factor, an incorrect factor exponential, or a distinct
ordered pair for which the stated time fails would reject the witness.
The Lean proof verifies the corresponding properties.

## Evidence

The concrete graph has 13,824 vertices and 59 connections.
Witness.six_vertex_transfer gives connectedness, noncommutativity,
actual unweighted adjacency, the order-six row permutation and
positive-time column equality for 30 ordered pairs. The proof uses a
signed group-ring identity, Walsh decomposition and a Kronecker sum.
The scoped axiom closure consists of propext, Classical.choice and
Quot.sound.

## Triage

- **Proved.** Witness.result answers the Tier 1 question in §7(ii).
  Witness.six_vertex_transfer gives a connected witness and phase +1.
  The quaternion central quotient gives an involution shift through
  its signed square law. The binary Walsh sums assemble the ternary
  shifts into an order-three translation at the same time.
  [Preregistration](https://github.com/the-omega-institute/trureturing/issues/42644)
- **Proved.** Product.six_vertex_mst works for any two finite groups with
  inverse-disjoint generating connections when the first group is
  nonabelian and their walks give row shifts of orders two and three at
  a common positive time. The lifted skew matrices commute and the
  product shift has order six. The positive residues of the power
  differences specify transfers on its entire orbit.
- **Literature bound.** Chan et al., Theorem 4.1, limit transfer sets to
  four on normal oriented Cayley graphs on finite solvable groups. Here
  the connections fail conjugacy closure. In the quaternion factor,
  conjugating an axis triple by a different axis in exactly one coordinate
  produces its inverse, which is excluded.
  [Related theorem](https://arxiv.org/html/2510.09873v2#S4.Thmtheorem1)
- **Open here.** This gives a lower bound of six for the unrestricted
  nonabelian case. Sharpness, a general upper bound, and the other
  questions in §7 remain unresolved by the construction.

## ASSUMED-UNVERIFIED

A general upper bound for nonabelian transfer sets and the other
questions in §7 remain outside this construction.
