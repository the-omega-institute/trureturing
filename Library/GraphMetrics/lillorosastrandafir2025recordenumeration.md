---
bibkey: lillorosastrandafir2025recordenumeration
authors: Adrián Lillo, Mercedes Rosas, and Stefan Trandafir
year: 2025
title: On the enumeration of records of rooted trees and rooted forests
doi: 10.48550/arXiv.2510.12536
url: https://arxiv.org/abs/2510.12536v1
claim: "Lemma 2.5 gives the earlier-block attachment rule, and §6 item 2 identifies the apparent match between the depth-two column and two-component labelled forests."
strata_touched:
  - D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks
  - D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo
license: citation-only
triage: anchor
---

# Record blocks and the depth-two forest count

## Verified locator

DOI 10.48550/arXiv.2510.12536. Version https://arxiv.org/abs/2510.12536v1.

Section 2.1 gives the bonsai decomposition and attachment data. In Lemma 2.5 the authors attach the first bonsai to the added root, the second to the first bonsai or the root, and each later bonsai to the union of all previous bonsais and the root. The graph representation of a forest attaches its roots to the added root. This is the rule used for record blocks headed by positive records, with $B_0=\{0\}$. [Version 1 PDF](https://arxiv.org/pdf/2510.12536v1)

Section 2, pp. 3–4, defines a record as the largest label on the path to the root and distinguishes the extra root $\circ$ from the $n$ counted vertices. Section 6, item 2, p. 20, defines depth by path-edge count and identifies the apparent agreement between the $k=2$ column of Table 4 and A083483. The formalization for #45921 uses these conventions and proves the count via root deletion and attachment at the component maxima. [Tree and root conventions](https://arxiv.org/pdf/2510.12536v1#page=3) · [Table 4](https://arxiv.org/pdf/2510.12536v1#page=20) · [Issue #45921](https://github.com/the-omega-institute/trureturing/issues/45921)

The earlier-block attachment rule also supplies a source for the distinct Duchi et al. Corollary 3.7 construction, which rotates record attachments between two classes of rooted trees. [Issue #45916](https://github.com/the-omega-institute/trureturing/issues/45916)
