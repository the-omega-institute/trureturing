---
slug: cicerone-2026-intermediate-dual-visibility
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.constructor_correct
---

# Dual visibility in the intermediate fault range

## Problem

Cicerone asks about existence of a dual set in the range
$\kappa_{\rm g}^{-}(G)\le k<\kappa_{\rm g}^{+}(G)$. A dual set $X$
requires $k+1$ internally vertex-disjoint shortest paths, avoiding $X$
internally, for each distinct nonadjacent pair with both endpoints in $X$
or both outside $X$. The extrema range over distinct nonadjacent pairs.
[Definition 2.2](https://arxiv.org/html/2612.20000v1#S2.Thmtheorem2) ·
[Published question](https://arxiv.org/html/2612.20000v1#S8.p3.1)

## Motivation

At diameter two the original shortest paths at a nonedge are indexed
by its common neighbors. The available neighbors are those outside
the selection. This lets neighborhoods in the complementary graph
impose conditions on the two membership classes.
[Lemma 4.1 and Corollary 4.2](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Gap

The reduction must encode both directions of satisfiability while
forcing a graph of diameter two and a positive fault parameter
equal to the smallest nonedge co-degree.
[Preregistration #45177](https://github.com/the-omega-institute/trureturing/issues/45177)

## Route

In the complement, a pair of opposite literals forces exactly one
selected literal for its variable. Each clause triangle has an edge
in one membership class. Its neighborhood union enforces that at least
one of the three literals is selected. Degree padding, the clause
helpers and the isolated complement vertices enforce the remaining
inequalities and give the exact co-degree extrema.

## Falsifier

A satisfying assignment whose literal selection fails an edge bound,
a dual set over an unsatisfiable formula, or a nonedge with co-degree
outside the claimed interval would invalidate the construction.

## Evidence

- `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.constructor_correct`
  proves the original shortest-path criterion, connectedness, diameter two,
  both attained extrema, satisfiability equivalence, and the vertex and
  adjacency-matrix length bounds for every normalized formula on at least
  three indexed variables, including formulas with an empty clause list.
- `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree.encoded_exact_three_iff_dual`
  proves the binary source-word equivalence using the same graph and
  preserves the order of clauses and literals.

## Triage

### Complexity of the explicit word language

Use the source encoding with a unary clause count, a unary length per
clause, and one sign bit followed by a unary zero-based variable index
per literal. Write each unary numeral as its number of ones followed
by zero. The target word is the unary order, unary fault parameter, and
full row-major binary adjacency matrix. A target word must describe a
simple graph of diameter two with $1\le k=\kappa_{\rm g}^{-}(G)<
\kappa_{\rm g}^{+}(G)$, and that graph must admit a dual set.

This language is NP-complete by the following mathematical algorithm
argument. Karp’s at-most-three-literal SAT is NP-hard. Delete tautologies
and repeated literals within clauses. Pad a two-literal clause by taking
both signs of one fresh variable in two clauses. Pad a unit clause by
taking the four sign choices of two fresh variables in four clauses.
A remaining empty clause can be sent to the unsatisfiable conjunction of
all eight polarity triples on three variables. Densely renumber the
occurring and fresh variables. This gives the exact-three encoding in
polynomial time and preserves satisfiability.
[Karp, Theorem 2 and the reduction on p. 98](https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf#page=14)

To emit the target, parse the source by reading the unary lengths and
checking each clause. Send a malformed word or a clause outside the
exact-three syntax to the empty word. On valid input, find the largest
variable index and append the fresh clause. A word of length $L$ gives
at most $L+3$ indexed variables and $L+1$ clauses. Count literal
occurrences by scanning the three slots per clause, compute the padding,
and enumerate the six vertex classes in fixed tag and index order.
For each ordered pair of these $N$ vertices, test inequality and the
complement edge rules using tag and index comparisons and at most a
clause lookup. There are $N^2$ such tests, each of which can scan the
whole clause list and polynomial-size vertex table on a tape. The
counts and indices have polynomial size by the vertex bound. These
loops give polynomial time including matrix output.

For membership in NP use an $N$-bit selection as a certificate. Check
the two headers, length, symmetry and zero diagonal. Scan all distinct
nonadjacent pairs, require at least one such pair, and count their
common neighbors. Require every count to be positive, the minimum
to equal $k\ge1$, and the maximum to exceed $k$. For same-membership
pairs also count common neighbors outside the selection and require
at least $k+1$. There are at most $N^3$ tests of candidate internal
vertices, each implementable by polynomial-length sequential scans
of the word and certificate. Positive counts certify connectedness
and, with a nonedge present, diameter exactly two.

The graph-word codec, total machine transducer, source-hardness theorem
for the encoded language, and polynomial witness verifier remain open
in Lean. A structural classification of yes-instances remains open.

## ASSUMED-UNVERIFIED

Literature priority beyond the search scope of the preregistration
remains unverified.
[Preregistration #45177](https://github.com/the-omega-institute/trureturing/issues/45177)
