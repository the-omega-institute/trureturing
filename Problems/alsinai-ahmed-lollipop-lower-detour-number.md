---
slug: alsinai-ahmed-lollipop-lower-detour-number
bibkey: alsinai2026detour
doi: 10.48550/arXiv.2611.26653
url: https://arxiv.org/abs/2611.26653v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lower_detour_different_distance
---

# The Lower Detour Different-Distance Number of Lollipops

## Problem

Alsinai and Ahmed, *Detour different-distance sets in graphs*, Problem 4.3, ask:

> Determine ddD for lollipops, barbells and tadpoles, and both numbers for grids, sunlets, snakes and generalized Petersen graphs.

This dossier concerns the lower number for lollipops. The lollipop
$L(m,n)$ attaches a path of $n\ge 1$ edges to a vertex of a clique of
order $m\ge 3$. A detour different-distance set is nonempty and proper,
and every vertex outside the set has distinct longest-simple-path distances
to its members. The lower number is the minimum cardinality over
inclusion-maximal sets of this kind.
[Source and verified locator](../Library/FiniteGeometry/alsinai2026detour.md)

## Motivation

Theorem 2.8 gives the upper number $n+1$. The lower number determines
how small a maximal detour different-distance set can be. The formal
theorem expresses it as the least element of the set of all maximal
orders, with $d=m-1$.

## Gap

The source leaves the lower number for lollipops in Problem 4.3. The
literature and repository search for a prior settlement is bounded to the
sources recorded in the preregistration. [Issue #35518](https://github.com/the-omega-institute/trureturing/issues/35518)

## Route

1. Compute and attain the longest simple-walk length between each pair.
   An added terminal leaf preserves old pair distances and adds one to
   the distances from the old terminal vertex.
2. The full pendant path is the unique maximal set without a
   nonattachment clique vertex. Every other maximal set contains exactly
   one such vertex. Its positive tail indices must contain integral
   midpoints of pairs and must contain $k$ if they contain $d+2k$,
   including the obstruction at $k=0$.
3. Successive gaps in a feasible set of at least two tail indices are
   equal and odd. When $n\le d$, the maximal feasible tail is
   $1,\ldots,\min(n,d-1)$. When $3\le d<n$, choose an odd prime $p$ and
   a pair $a,b=a+p$ with $1\le a<d<b\le n$, $a\equiv d\pmod{2}$,
   $a\le p$, and $b+p>n$. Since $a$ is below $d$ and $b$ has parity opposite
   to $d$, the pair avoids the mixed-index closure trigger. Any feasible
   progression containing the pair has positive gap dividing $p$. Gap $1$
   would include the forbidden index $d$. With gap $p$, the pair exhausts
   the progression because $a-p\le0$ and $b+p>n$.
   When $d=2$ and $n\ge1$, choose an odd prime $p$ with $n+2<2p$ and
   $p\le n+2$. The upper bound places the positive singleton index $p-2$
   on the tail, with $p=3$ giving index $1$ when $n=1$. Any feasible
   progression of at least two terms has first index $s$ and gap $c=s+2$,
   so containing $p-2$ forces $c$ to divide $p$. Since $c>1$, we have $c=p$,
   and the second index $2p-2$ exceeds $n$. The singleton is therefore maximal.

## Falsifier

A simple path longer than the distance formula, a maximal set smaller
than the claimed minimum, or the absence of an attaining maximal set
would contradict the result. Maximality quantifies over every feasible
superset.

## Evidence

The frozen theorem proves attainment and the lower bound. Its statement
ID is
`sha256:7cd5cbbf7abc7d59d0a36b1b617c96bc8d6075a5f1c1baae3c21cd85ed64e2fa`.
[Lean statement and proof](../D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lean)

## Triage

`theorem`

### What the settlement shows

- Proved in Lean. For $d=2$ the lower number is $2$. For $d\ge3$ it is
  $n+1$ when $n<d$, $d$ when $n=d$, and $3$ when $n>d$.
  [Settling theorem](../D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lean)
- Proved in Lean. Maximal sets containing a nonattachment clique vertex reduce
  to an arithmetic closure problem on the tail. Equal odd gaps and
  exclusion of index $d$ give the lower bounds, and the interval,
  prime-gap pair and singleton constructions attain them. The proof
  uses `maximalOrders_iff`, `feasible_progression`,
  `maximal_feasible_short`, `feasible_prime_pair` and `feasible_two_clique`.
  [Lean proof](../D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lean)
- Consequence of Theorem 2.8 and the lower formula. The two numbers
  coincide exactly when $n<d$. For $n=d$, the lower number is $d<n+1$.
  For $n>d$, the lower number is at most $3<n+1$. For $n<d$, including
  $d=2,n=1$, the lower formula is $n+1$.
  [Theorem 2.8 locator](../Library/FiniteGeometry/alsinai2026detour.md)
- Open here. The other graph families in Problem 4.3 are outside the
  lollipop settlement.

## ASSUMED-UNVERIFIED

The bounded literature search does not establish priority over all
other treatments of the problem.
