---
slug: cicerone-2026-kneser-plus-five-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Outer Kneser visibility at order k + 5

## Problem

For each natural number $k\ge 60$, put $n=k+5$ and $N=\binom n2$.
The greatest attainable outer cardinality in $K(n,2)$ is $N-k-9$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair with at least one selected endpoint
needs $k+1$ internally disjoint shortest paths in the original graph
with internal vertices outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

For $k\ge 60$, the order $n=k+5$ satisfies $7\le n\le 2k+5$ and
$k+1<\binom{n-3}{2}$. This is a slice of the remaining range of
Problem 1. Theorem 6.8 applies at $n\ge 2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent Kneser vertices have a ground triple as
their union. Call a triple active when it contains at least one
selected pair. Each active triple needs at least $k+1$ omitted
pairs disjoint from it. The result on this slice gives both the
upper bound and an attaining family.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

By downward closure, thin a putative larger selection to exactly
$k+8=n+3$ omissions. An active triple can touch at most seven
omitted edges. For any ground vertex $v$, there is a selected
pair among the other vertices because $\binom{n-1}{2}>n+3$.
Together they form an active triple through $v$, so every degree
in the omitted graph is at most seven.

Let $s$ count vertices of omitted degree at least two. The degree
sum gives $2(n+3)\le n+6s$, so $s\ge12$. For any $v$, choose a
degree-at-least-two vertex $u$ outside the closed neighborhood
of $v$, which contains at most eight vertices. Choose a third
vertex outside both closed neighborhoods, whose union has size
at most sixteen. This independent triple is active and touches
at least $d(v)+2$ omitted edges, so $d(v)\le5$.

The degree sum now gives $2(n+3)\le n+4s$, so $s\ge18$.
With maximum degree five the closed neighborhoods used in the
two choices have sizes at most six and union size at most twelve.
Both added vertices can therefore be chosen to have degree at
least two. The independent triple touches at least $d(v)+4$
omissions, so $d(v)\le3$.

With degrees at most three, the degree sum forces at least six
vertices of degree three. Choose one and two degree-three
vertices outside its closed neighborhood, which contains at
most four vertices. The triple has at most one internal edge and
is active. Its degree sum is nine, so it touches at least eight
omissions, contradicting the cap of seven.

For attainment, omit two disjoint copies of $K_4$ and a cycle
on the remaining $n-8$ ground vertices, with no edges between
components. The omitted graph has $6+6+(n-8)=k+9$ edges.
A triple containing a cycle vertex has degree sum at most eight.
A triple wholly on clique vertices contains two in the same
clique, so subtracting their internal edge from its degree sum
of nine gives an upper bound of eight touched omissions.
Every triple therefore leaves at least $k+1$ disjoint omissions.

## Falsifier

An outer selection of size $N-k-8$ contradicts the upper bound.
An active triple with fewer than $k+1$ disjoint omissions in the
complement of the two cliques and cycle invalidates the attaining
construction.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive.outer_five_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`OuterShortest`.

## Triage

Tier 1. The result covers order $n=k+5$ for every natural $k\ge 60$.
[Issue #45111](https://github.com/the-omega-institute/trureturing/issues/45111)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for this slice
remains unverified.
[Issue #45111](https://github.com/the-omega-institute/trureturing/issues/45111)
