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
is unrestricted, and isolated vertices are allowed. The scope is $s>0$. [Question 1.11](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11) · [Definition 4.1](https://arxiv.org/html/2611.10196v1#S4.Thmtheorem1) · [Issue #40454](https://github.com/the-omega-institute/trureturing/issues/40454)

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

For four high vertices, base order $n$ is at least $s$. At $n=s$ every row is
active. If there are zero internal ornament arcs, the first high column
balances all labels $1,\ldots,s$ with signs $\pm1$. Modulo two this implies
that $s(s+1)/2$ is even, which excludes $n=s$ for residues 1 and 2 modulo 4.

## Falsifier

A feasible join with fewer than four high vertices, a feasible join below a
claimed minimum, or a failure of attainment contradicts the classification.
For $s\ge3$ and $k=4$, a zero-internal-arc join of smaller base order would
contradict the sharp order clause.

## Evidence

An edgeless base on labels $1,2$ supports all three positive minima. Use the
directed cycle $3\to4\to5\to6\to3$ at one site, the arcs $4\to3$, $5\to3$,
$3\to6$ at two sites and order four, and the arcs $4\to3$, $3\to7$ at two sites
and order five. Append isolated vertices to extend the order of the first and
third witnesses. For $s\ge3$, start with equal-sum partitions
$1+2=3$, $1+4=2+3$, $1+3+4=2+6$, and $4+7=1+2+3+5$ for $s=3,4,5,6$.
Unused labels get sign zero. Appending four consecutive labels with signs
$(+,-,-,+)$ preserves the zero signed sum and adds four sites. The products
with the four high signs $(+,-,-,+)$ orient cross arcs with zero weight in
both blocks. At $k=4$ the construction attains the sharp base order with both
internal graphs edgeless. Padding with isolated high vertices preserves zero
internal arcs for larger $k$. [Formal result](../Blueprint/D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.md)

## Triage

For $s>0$, the feasible counts are empty for $k<4$. Otherwise the least count is four
for $s=1$, three for $s=2$ and $k=4$, two for $s=2$ and $k\ge5$, and zero
for $s\ge3$. This scope uses the generalized attachment of Definition 4.1.
For $s\ge3$ and $k=4$, the least base order among all permitted bases giving
zero internal arcs is $s$ for residues 0 and 3 modulo 4 and $s+1$ for residues
1 and 2. An edgeless base attains each sharp bound. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40454#issuecomment-7444116048)

For $s\ge3$ and $k\ge4$, the feasible base orders with zero internal ornament
arcs form an upper interval, and every order in it is attained on an edgeless
base. The endpoint is $s+1$ for $k\in\{4,5\}$ and $s\equiv1,2\pmod4$, and
$s$ otherwise. [Base-order classification](../Blueprint/D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification.md) · [Issue #40501](https://github.com/the-omega-institute/trureturing/issues/40501)

## ASSUMED-UNVERIFIED

Prior publication of the full generalized classification and completeness of
the citing-work search beyond arXiv:2611.10196v1 remain unverified.
