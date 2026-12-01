---
bibkey: diksteinoppenheimvalentinerbranth2026cosystolic
authors: Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth
year: 2026
title: Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs
doi: null
url: https://arxiv.org/abs/2611.16295v1
claim: Appendix B Definition B.1 defines the indexed common-vertex nerve; Lemma B.3 transfers triangular filling cost through a cover by actual subcomplexes.
strata_touched:
  - D5/S3/Topology/QuantitativeFillings/CountedDeformation
  - D5/S3/Topology/QuantitativeFillings/ThreeShortLoops
  - D5/S3/Topology/QuantitativeFillings/IndexedCover
  - D5/S3/Topology/QuantitativeFillings/MemberFillings
  - D5/S3/Topology/QuantitativeFillings/Canonicalization
  - D5/S3/Topology/QuantitativeFillings/StutterNormalization
  - D5/S3/Topology/QuantitativeFillings/CertificateTransfer
license: citation-only
triage: anchor
---

# Counted nerve fillings

## Verified locator

https://arxiv.org/abs/2611.16295v1

[Appendix B, Definition B.1 and Lemma B.3](https://arxiv.org/html/2611.16295v1#A2)
uses an indexed cover of vertices and edges by nonempty connected subcomplexes.
Equal members with different indices remain different nerve vertices. A nerve
face means the members share a source vertex; pairwise intersections alone do
not suffice.

The member and nonempty pair-intersection diameters are bounded by natural
numbers D1 and D2, both at least one. Every member loop of length at most
2 D1 + 2 D2 + 1 has a member contraction using at most R triangle moves.
Backtracking is free and intermediate lengths are unrestricted. Canonicalizing
a source loop of length n costs at most 3 R n. Each genuine nerve triangle
costs at most 3 R: three loops inside separate members have lengths at most
2 D1 + 2 D2, using paths from pair-intersection points to a common vertex.
The six member-center paths cannot be treated as one short member loop.

The published lemma assumes connectedness and states an extended area-function
bound for positive length. The finite-certificate formulation concerns each
based source loop and a supplied contraction of its particular nerve loop;
it requires neither global connectedness nor finiteness. At R = 0 this does
not assert a convention for zero times infinite area.
The finite-certificate theorem allows all natural D1, D2 and R; the source's
positive D1 and D2 assumptions are not needed for this formulation.
