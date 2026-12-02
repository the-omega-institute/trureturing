---
slug: manna-mandal-2026-sylow-bounds
bibkey: mannamandal2026primeindexelements
doi: 10.48550/arXiv.2611.27642
url: https://arxiv.org/abs/2611.27642v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CyclicPrimePowerAction
---

# The Sylow root bound and the cyclic-child bound

## Problem

Manna–Mandal, Problem 7.10, second question, asks whether (H1) implies (H2)
for finite nilpotent groups K of odd order. For every prime p dividing
|K|, take the Sylow p-subgroup P of K and write m_p = |K|/|P|.
(H1) requires the number of order-p subgroups in P to be at most 2m_p.
(H2) requires, for every nontrivial cyclic subgroup C of P, the number
of cyclic overgroups D in P having C as a maximal subgroup to be at most
2φ(|C|)m_p − 1. [Versioned PDF, pp. 13–15](https://arxiv.org/pdf/2611.27642v1)

## Motivation

Theorem 7.6 gives both bounds as necessary conditions for Hamiltonicity
of the prime-index elements graph of K × C₂ in the stated range.
Corollary 7.8(iii) obtains the second bound from the first for abelian
Sylow factors in its setting. The cyclic prime-power subgroup lattice
provides a comparison case with at most one child at any cyclic subgroup.

## Gap

A counterexample must satisfy the root bound at every prime dividing |K|
and have at least one nontrivial cyclic subgroup exceeding its child bound.

## Route

Let P be the order-729 algebra group whose elements are six coordinates
over the field of three elements, with multiplication u + v + uv in the
coordinate algebra. Take K = P × C₂₃. Cubing in P lands in its central
top-degree line C of order three. The zero fiber has size 81 and each
nonzero fiber has size 324. There are 80 elements of order three and
648 elements of order nine. Each order-nine cyclic subgroup contains C.

## Falsifier

The witness would fail if a prime divisor of |K| were omitted, a cyclic
overgroup were counted more than once, C had order one, or a child bound
were computed using the order of K × C₂ in place of the order of K.

## Evidence

The unique Sylow 3-subgroup has 40 subgroups of order three and index 23.
The unique Sylow 23-subgroup has one subgroup of order 23 and index 729.
Thus 40 ≤ 46 and 1 ≤ 1458. The subgroup C has 108 cyclic children of order
nine, exceeding 2φ(3) · 23 − 1 = 91. K is nilpotent and has order
16,767. The associated graph group K × C₂ has order 33,534.

## Triage

The typed result is the negation of the implication restricted to the
second question. Joint sufficiency and Hamiltonian path-to-cycle are
separate questions.

## ASSUMED-UNVERIFIED

Priority beyond the cited preprint and correspondence with any later
version are unverified.
