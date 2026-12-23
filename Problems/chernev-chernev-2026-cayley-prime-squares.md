---
slug: chernev-chernev-2026-cayley-prime-squares
bibkey: chernevchernev2026cayleyfill
doi: 10.48550/arXiv.2611.25532
url: https://arxiv.org/abs/2611.25532v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq
  - D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order49
  - D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order121
  - D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order289
---

# Identifying Cayley-table fillings at prime-square orders

## Problem

Section 6 of *On the Smallest Cayley Table Fill That Uniquely Determines
a Group* asks for the minimum filling at higher orders. For every prime
$p$ and natural number $k$ satisfying $2^k < p$ and
$\binom{3k}{2} < p^2$, the scoped problem asks whether $k+1 \le a(p^2)$.
It also asks for the exact values at $49$, $121$, and $289$.
[Source, §§2, 5 and 6](https://arxiv.org/pdf/2611.25532v1) · [Follow-up scope and provenance](https://github.com/the-omega-institute/trureturing/issues/37387)

The number $a(n)$ is the minimum cell count of a realizable partial
table whose realizing groups are all isomorphic. One bijection from the
$n$ labels to the group assigns rows, columns and entries. The identity
may carry any label. [Order-25 definitions and settlement](../Blueprint/D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.md)

## Motivation

At prime-square order the cyclic and elementary abelian groups have
different exponents. A short sequence of products can force a generator.
To prove a minimum, one must also exclude every realizable filling with
fewer cells, including fillings that repeat labels across different cells.

## Gap

Table 1 ends at order 23 and §6 poses the higher-order direction.
The order-25 result gives the minimum there and excludes identification
with at most two cells for primes at least five. The present scope adds
a lower bound with variable $k$ and the three listed exact minima.

## Route

A row for a product is a sum of two differences of unit rows, allowing
a zero row in either difference. A row equating two labels is a single
difference. Multilinearity bounds every square minor by $2^k$ in
absolute value when there are at most $k$ product rows. For each of
the base and collision-augmented systems, a nonzero minor of size equal
to the rational rank has determinant coprime to $p$. Clearing
denominators in the Schur complement lets the pivot count solutions over
both $\mathbb Z/p^2\mathbb Z$ and $(\mathbb Z/p\mathbb Z)^2$.

A collision has the full solution count in both models if its row
preserves rank and a fraction $1/p^2$ in both if its row raises rank.
An injective solution in one model excludes the first case. At most
$\binom{3k}{2}$ collisions then leave an injective solution in the
other, which extends to a labeling of the whole group.

The explicit cyclic fillings use the exponent chains $1,2,4,8$,
$1,2,3,6,12$, and $1,2,4,8,9,18$. Each final exponent is $p+1$.
The distinct first and final labels force the $p$-th power of the
element labeled $1$ to differ from the identity, hence that element
generates the group.

## Falsifier

A realizable identifying filling with at most $k$ cells for admissible
$p,k$ would contradict the transfer bound. A noncyclic realization
of one of the three specified addition-chain fillings would contradict
its upper-bound argument.

## Evidence

$k+1 \le a(p^2)$ under both strict inequalities, with
$a(49)=3$, $a(121)=4$, and $a(289)=5$.
[Lower bound](../Blueprint/D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.md) · [Exact values](../Blueprint/D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.md)

## Triage

The conclusion covers the stated sufficient inequalities and the three
exact minima. The general higher-order problem extends beyond this scope.

## ASSUMED-UNVERIFIED

The cited versioned table and the OEIS inventory checked in the follow-up
omit the three exact values. Independent publication priority remains
unverified. [Table 1](https://arxiv.org/pdf/2611.25532v1) · [OEIS A387855](https://oeis.org/A387855) · [Follow-up literature scope](https://github.com/the-omega-institute/trureturing/issues/37387)
