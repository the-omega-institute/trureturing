---
slug: chernev-chernev-2026-cayley-order-25
bibkey: chernevchernev2026cayleyfill
doi: 10.48550/arXiv.2611.25532
url: https://arxiv.org/abs/2611.25532v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25
---

# The minimum identifying Cayley-table filling at order 25

## Problem

Section 6 of *On the Smallest Cayley Table Fill That Uniquely Determines
a Group* asks for the minimum filling at higher orders. The order-25
instance asks for the least number of cells in a realizable partial
Cayley table on 25 labels for which all realizing groups are isomorphic.
[Source, §§2 and 6](https://arxiv.org/pdf/2611.25532v1) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37149)

| Clause | Lean interpretation |
| --- | --- |
| Shared labels | `Label n` is `Fin n`. The same label set indexes rows, columns and entries. |
| Partial table | `Filling n` stores finitely many ordered triples and requires a single entry at each specified row and column. |
| Completion up to relabeling | `Realizes P G` supplies one bijection `Fin n ≃ G` for the entire table, preserving each specified product. Its existence fixes the group order, and the convention prescribes no identity label. |
| Unique group type | `Identifies P` requires a realization and a multiplicative equivalence between any two realizing groups. |
| Minimum | `a n` takes the infimum in the naturals of the cell counts of identifying fillings. The order-25 proof exhibits a member of that set and excludes every smaller count. |

## Motivation

The minimum measures how many entries can force the group up to
isomorphism. Table 1 ends at order 23. Order 25 permits a cyclic group
and an elementary abelian group, whose different exponents can be
detected by a short chain of products. [Source, §§5 and 6](https://arxiv.org/pdf/2611.25532v1)

## Gap

The broad direction leaves the order-25 optimum unspecified. A three-cell
cyclic witness gives an upper bound. The lower bound requires every
realizable pattern on at most two cells to admit realizations in two
different isomorphism types.

## Route

Prescribe `(1,1) ↦ 2`, `(2,2) ↦ 4` and `(4,2) ↦ 6`.
They hold in the cyclic group in additive coordinates modulo 25. In any
realization the element with label 6 is the sixth power of the element
with label 1. Distinct labels exclude order dividing 5 for the element
with label 1. Its order divides 25, so it generates the whole group.

The lower bound enumerates equality patterns on the six slots of two
products. For each pattern, Lean checks either assignments in the cyclic
and elementary abelian models or a linear combination of the two
equations that implies a collision of distinct labels. Completeness is
proved by mapping each slot to the first slot in its equality class. An
injective assignment on the occurring labels extends to a full labeling.
A singleton cell can be used twice in the equations. The empty filling
has both realizations directly.

## Falsifier

An identifying filling of size at most two would contradict the lower
bound. A noncyclic realization of the specified three-cell witness would
contradict the upper-bound argument.

## Evidence

`D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25`
proves the minimum is 3. Its proof uses the verified exhaustive
certificate and the explicit three-cell witness.
[Lean source](../D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.lean)

## Triage

### What the settlement shows

The exact value at order 25 is 3. For every prime `p ≥ 5`,
`at_most_two_does_not_identify_prime_sq` in the same module excludes
identification with at most two cells at order `p ^ 2`. The integer
certificate assignments have span at most six and therefore transfer
to both models when `p ≥ 7`. This establishes the lower bound for
that family and leaves exact values at other higher orders outside
this result. [Lean source](../D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.lean)

## ASSUMED-UNVERIFIED

Order 25 is one case of the first higher-order research direction in §6 of arXiv:2611.25532v1. Table 1 in §5 ends at order 23. The authors' published group witnesses cover only orders 6, 8, 12, 16, 18, and 20, and the OEIS A387855 b-file ends at order 23. The exact value at order 25 is absent from those three inventories. Literature priority remains unknown. [Chernev and Chernev, §5 Table 1 and §6](https://arxiv.org/pdf/2611.25532v1) · [Authors' group witnesses](https://github.com/colan1ch/Cayley_tables_unique/tree/HEAD/Group_section) · [OEIS A387855 b-file](https://oeis.org/A387855/b387855.txt)
