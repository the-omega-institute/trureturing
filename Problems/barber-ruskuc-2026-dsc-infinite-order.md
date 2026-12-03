---
slug: barber-ruskuc-2026-dsc-infinite-order
bibkey: barberruskuc2026diagonalsubsemigroups
doi: 10.48550/arXiv.2602.17286
url: https://arxiv.org/abs/2602.17286v2
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/FiniteOttoCongruence.result
---

# A DSC group with an infinite-order element

## Problem

Callum Barber and Nik Ruškuc state the question in §1, printed p. 2,
of *Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups*.
[Pinned primary edition](https://arxiv.org/pdf/2602.17286v2#page=2)

> It is currently unknown whether there exists a DSC group that contains an element of infinite order.

The target is the existence of a group $G$ and an element $g\in G$ such
that $g^n\ne 1_G$ for every positive natural number $n$ and every
reflexive relation $R$ on $G$ compatible with multiplication is an
equivalence relation. Compatibility means that for all $x,y,u,v\in G$,
$R(x,y)$ and $R(u,v)$ imply $R(xu,yv)$. Reflexivity and compatibility
are the entire premise on $R$. Multiplication is the only operation in
the signature for this premise.

## Motivation

Periodic groups supply DSC examples. The question asks for one group in
which DSC coexists with an infinite-order element. The motivating D5
declaration is a related result about semigroup congruences and has no
role in the proof. [Issue #37560](https://github.com/the-omega-institute/trureturing/issues/37560)

## Gap

An infinite-order element alone does not imply DSC. The construction
needs a group in which all reflexive, multiplicatively compatible
relations become symmetric and transitive, including relations for
which inverse preservation was never assumed.

## Route

From $R(x,y)$, right multiplication by the diagonal pair
$(y^{-1},y^{-1})$ gives $R(xy^{-1},1_G)$. If every group element is
conjugate to its inverse, diagonal conjugation then gives
$R(yx^{-1},1_G)$. Right multiplication by $(x,x)$ gives $R(y,x)$.
For transitivity, multiply $(x,y)$, $(y^{-1},y^{-1})$, and $(y,z)$
in that order to obtain $(x,z)$.

In the infinite dihedral group, the reflection indexed by zero
conjugates every rotation to its inverse. Each reflection is its own
inverse. The unit rotation has infinite order by
`DihedralGroup.orderOf_r_one` at modulus zero and
`orderOf_eq_zero_iff'`.

## Falsifier

A reflexive, multiplicatively compatible relation on the infinite
dihedral group that fails symmetry or transitivity would defeat the
DSC witness. A positive exponent returning its unit rotation to the
identity would defeat the order witness.

## Evidence

The settling declaration is
`D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element`.
It chooses a group and a group structure, then proves `IsDSC G` and
exhibits one element satisfying every positive power inequality.
`IsDSC` expands to exactly the quantified relation condition above.
The proof uses `propext`, `Classical.choice`, and `Quot.sound`.
[Library note](../Library/Semigroups/barberruskuc2026diagonalsubsemigroups.md)

## Triage

`theorem`. The infinite dihedral group answers the existence question
affirmatively. The conjugacy criterion gives a sufficient condition
for DSC in arbitrary groups.

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search is unverified.
