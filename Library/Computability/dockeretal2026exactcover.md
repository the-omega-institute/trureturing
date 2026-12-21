---
bibkey: dockeretal2026exactcover
authors: Janosch Döcker, Britta Dorn, Hannah Van Santvliet, Katrin Willger
year: 2026
title: "Connecting k-Dimensional Matching and Exact Cover by k-Sets: A complete complexity classification of k-Partitioned 1-in-3-SAT for planar, linear and 3-connected instances"
doi: null
url: https://arxiv.org/abs/2611.31145v1
claim: "Sections 3 and 8 give the positive exact-one equality and collection gadgets, and the incidence transpose from partitioned exact-one to exact cover."
strata_touched:
  - D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C
license: citation-only
triage: anchor
---

# Exact-one constraints and regular exact cover

Lemmas 3.1 and 3.3 give the double-clause and collection gadget properties. Lemmas 3.4 and 3.5 use duplication and equality across occurrences in reductions from positive 1-in-3-SAT. Theorem 8.10 in §8 transposes variables and clauses to sets and elements. Its set construction uses the distinctness ensured by the source incidence conditions.

The graph-threshold proof uses these gadget and incidence ideas. The Lean reduction carries its own occurrence normalization, explicit row-distinctness proof, binary emission and time bound. Its conclusion preserves existence of a solution. The paper's parsimonious and restricted-class conclusions have their own hypotheses.

[Version 1, §3](https://arxiv.org/pdf/2611.31145v1#page=5) · [Theorem 8.10](https://arxiv.org/pdf/2611.31145v1#page=34)

## Verified locator

Version 1, Lemmas 3.1 and 3.3–3.5 and Theorem 8.10. [arXiv:2611.31145v1](https://arxiv.org/abs/2611.31145v1)
