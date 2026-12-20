---
bibkey: duchilillopuertorosastrandafir2026genesis
authors: Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir
year: 2026
title: The genesis sequence, tree records and endofunctions
doi: 10.48550/arXiv.2601.07938
url: https://arxiv.org/abs/2601.07938v1
claim: "Corollary 3.7 equates the two tree counts and Section 6, item 1 asks for a direct bijective proof."
strata_touched:
  - D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks
  - D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation
  - D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection
  - D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo
license: citation-only
triage: anchor
---

# The genesis sequence, tree records and endofunctions

## Verified locator

DOI 10.48550/arXiv.2601.07938. Version https://arxiv.org/abs/2601.07938v1.

Section 1 gives the rooted labelled-tree carrier. Section 3.1, pp. 13–14, defines the bonsai decomposition and record code. Section 3.2, p. 15, defines doubly record-covering pairs. Corollary 3.7 is on p. 17 and the question is Section 6, item 1, p. 24. [Version 1 PDF](https://arxiv.org/pdf/2601.07938v1)

## Source statement and coding

> We pose as a question of interest the construction of a direct bijective proof of Corollary 3.7.

For positive $n$, the two classes consist of trees on $[n]_0$ rooted at $0$. In the first class no two consecutive positive records in increasing label order are related by strict ancestry. In the second class $n$ is a child of $0$. A positive record exceeds all its strict ancestors. [Corollary 3.7](https://arxiv.org/pdf/2601.07938v1#page=17) · [Question](https://arxiv.org/pdf/2601.07938v1#page=24)

Section 3.1 gives the record code on labels $1,\ldots,n-1$. At a nonrecord it keeps the original parent. At a record it takes the parent of the next larger record. The authors credit Kreweras and Moszkowski and Picciotto for the code. Their extended endofunction in Section 3.2 fixes $0$ and $n$. For the direct tree map the entry at $n$ is $0$, and the other entries agree with the published code. [Sections 3.1–3.2](https://arxiv.org/html/2601.07938v1#S3) · [Kreweras–Moszkowski](https://doi.org/10.1016/0012-365X(91)90138-R) · [Picciotto](https://arxiv.org/abs/1710.08463)

The Table 4 formalization uses the same rooted graph and record-block interfaces to classify components after deleting the root. Its correspondence pairs trees of record-depth sum two with two-component forests. [Lillo–Rosas–Trandafir source note](lillorosastrandafir2025recordenumeration.md) · [Issue #45921](https://github.com/the-omega-institute/trureturing/issues/45921)
