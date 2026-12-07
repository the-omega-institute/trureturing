---
bibkey: barberruskuc2026diagonalsubsemigroups
authors: Callum Barber and Nik Ruškuc
year: 2026
title: Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups
doi: 10.48550/arXiv.2602.17286
url: https://arxiv.org/abs/2602.17286v2
claim: Section 1 asks for a DSC group with an element of infinite order, with compatibility tested for multiplication alone.
strata_touched:
  - D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder
license: citation-only
triage: anchor
---

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2602.17286

Versioned source: https://arxiv.org/abs/2602.17286v2

Full text: https://arxiv.org/pdf/2602.17286v2#page=2

Section 1 of arXiv:2602.17286v2 defines diagonal subsemigroups and DSC on
printed p. 1 and states the existence question in the first paragraph of
printed p. 2. [Pinned primary edition](https://arxiv.org/pdf/2602.17286v2#page=2)

> It is currently unknown whether there exists a DSC group that contains an element of infinite order.

A diagonal subsemigroup is a reflexive, multiplicatively compatible relation.
A congruence is a compatible equivalence relation. The group is considered
in the semigroup signature, with multiplication as its sole operation.
The source allows the group and the infinite-order element to be chosen
together.

## Literature and reuse limits

The source identifies periodic groups as DSC and the additive group of
integers as an example with an infinite-order element that fails DSC.
The bounded qualification in the issue located the earlier definition
and periodic examples but no prior resolution. Global priority and
completeness of the literature search are `ASSUMED-UNVERIFIED`.
[Issue #37560](https://github.com/the-omega-institute/trureturing/issues/37560)

Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` supplies
`DihedralGroup`, its multiplication and inversion formulas, and
`DihedralGroup.orderOf_r_one`. The rotation index type is `ZMod 0` in
the infinite case.
