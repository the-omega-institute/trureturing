---
bibkey: kurz2012minimum
authors: Sascha Kurz
year: 2012
title: "On minimum sum representations for weighted voting games"
doi: 10.1007/s10479-012-1108-3
url: https://arxiv.org/abs/1103.1445v2
claim: "Table 2 enumerates weighted voting games on one through nine voters up to symmetry."
strata_touched:
  - D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder
license: citation-only
triage: anchor
---

# Weighted voting game counts and the scope of row-order transport

## Verified locator

- DOI: https://doi.org/10.1007/s10479-012-1108-3
- URL: https://arxiv.org/abs/1103.1445v2
- Table 2 in Section 3 of the [arXiv v2 text](https://arxiv.org/html/1103.1445v2#S3.T2)
  counts weighted games up to symmetry of voter labels. Its order is an order of voter
  classes.

## Applicability to row deletion

The repository's row-order theorem concerns a supplied order of incidence rows. It requires
inclusion of the entire retained family, agreement at all selected positions, an increasing
selection, and a two-change bound on all old occupied masks outside the designated mask.
Restricting masks carries that bound to all groups outside the designated image. If the image
is constant, all retained groups satisfy the bound. Distinct listed retained rows then supply
a varying group through an axis that distinguishes two rows.

The enumeration in Table 2 supplies game counts. The transport conclusion follows from mask
restriction and the change bound for a subsequence.
