---
bibkey: blazsiknagy2016partitionplanes
authors: Zoltán Blázsik, Zoltán Lóránt Nagy
year: 2016
title: "Partition dimension of projective planes"
doi: 10.48550/arXiv.1611.09637
url: https://arxiv.org/abs/1611.09637v1
claim: "Theorem 1.6 gives an asymptotic upper bound (4+o(1)) log₂ q for the partition dimension of the incidence graph of an arbitrary finite projective plane of order q. Section 3 constructs resolving partitions using pencils on the two sides and separating sets."
strata_touched:
  - D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils
license: citation-only
triage: anchor
---

# Partition dimension of projective planes

Blázsik and Nagy use a support flag, subsets of point and line pencils,
and a second family of separating sets. The displayed finite count at
the end of §3 is $4\lceil\log_2 q\rceil+5$. Its use at a particular order
requires checking the greedy choices, including the displayed remaining
lower bound $q/8-\log_2 q-6$ on p. 8.

Splitting every resolving-partition class into its nonempty point and
line parts gives a proper neighbor-locating coloring with at most twice
as many classes. For two points sharing a refined class, every nonempty point part
has the same distance from both, either zero if it contains both or two
if it contains neither. An original class that distinguishes the points
therefore has a nonempty line part where their distances differ. Those
distances are one and three according to incidence. The dual argument treats two lines. This
transfer yields the upper bound $(8+o(1))\log_2 q$ for the neighbor-locating
parameter, and thus for the locating parameter.

## Verified locator

- [DOI](https://doi.org/10.48550/arXiv.1611.09637) · [arXiv v1](https://arxiv.org/abs/1611.09637v1)
- [Theorem 1.6, p. 2](https://arxiv.org/pdf/1611.09637v1#page=2) · [Pencil construction, §3, pp. 4–9](https://arxiv.org/pdf/1611.09637v1#page=4)
