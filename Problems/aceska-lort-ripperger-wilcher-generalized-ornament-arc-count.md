---
slug: aceska-lort-ripperger-wilcher-generalized-ornament-arc-count
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_le_degree
---

# Minimum internal arc count of a generalized DDMOG ornament

## Problem

Aceska, Lort, Ripperger and Wilcher pose the following question as Question 1.11.

> Given positive integers $s$ and $k$, what is the fewest number of arcs an $s$-node ornament with $k$ vertices can have?

Take the generalized attachment of Definition 4.1 and equation (7). Keep the
internal arcs and consecutive DDM labeling of a finite oriented base and
assign the ornament the next $k$ labels. Require the joined graph to be
oriented and DDM with exactly $s$ base vertices incident to cross arcs. The
minimum counts only arcs with both endpoints in the ornament. The base order
is unrestricted, and isolated vertices are allowed. [Question 1.11](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11) · [Definition 4.1](https://arxiv.org/html/2611.10196v1#S4.Thmtheorem1) · [Issue #40454](https://github.com/the-omega-institute/trureturing/issues/40454)

## Motivation

Allowing general cross arcs lets the two label blocks balance through several
neighbors at each vertex. The minimum measures how many internal arcs are
still required after using that freedom.

## Gap

Proposition 4.2 gives zero internal arcs for an ornament of order $3m$ on a
DDMOG base of order $n\ge 3$ when a Langford sequence of order $m$ and defect
$n+1$ exists. It covers $3\le s\le n$ under those conditions. The generalized
minimum with free base order asks for every pair $(s,k)$, including one or two
sites and orders below four. [Proposition 4.2](https://arxiv.org/html/2611.10196v1#S4.Thmtheorem2)

## Route

At a site, the incoming and outgoing high-label sums must agree. For at most
three high labels this excludes any active site. The degree bound at
nonisolated joined vertices bounds the number of internal arcs for one or two
sites. With one site, a surviving three-arc triangle would force three distinct
labels to have all pairwise differences equal in magnitude. With two sites and
four high labels, each nonzero balanced row has signs $(+,-,-,+)$ up to overall
sign. A two-arc matching would then assign equal absolute weights to endpoints
whose distinct partner labels force different absolute weights.

## Falsifier

A feasible join with fewer than four high vertices, a feasible join below a
claimed minimum, or a failure of attainment contradicts the classification.

## Evidence

An edgeless base on labels $1,2$ supports all three positive minima. Use the
directed cycle $3\to4\to5\to6\to3$ at one site, the arcs $4\to3$, $5\to3$,
$3\to6$ at two sites and order four, and the arcs $4\to3$, $3\to7$ at two sites
and order five. Append isolated vertices to extend the order of the first and
third witnesses. For $s\ge3$, give signs $+1$ to base labels $1$ through $s-1$
and sign $-1$ to their sum. The products with the four high signs $(+,-,-,+)$
orient cross arcs with zero weight in both blocks, even with an edgeless
ornament. [Formal result](../Blueprint/D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.md)

## Triage

The feasible counts are empty for $k<4$. Otherwise the least count is four
for $s=1$, three for $s=2$ and $k=4$, two for $s=2$ and $k\ge5$, and zero
for $s\ge3$. This scope uses the generalized attachment of Definition 4.1.

## ASSUMED-UNVERIFIED

Prior publication of the full generalized classification and completeness of
the citing-work search beyond arXiv:2611.10196v1 remain unverified.
