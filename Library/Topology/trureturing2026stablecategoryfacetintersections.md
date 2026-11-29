---
bibkey: trureturing2026stablecategoryfacetintersections
authors: Trureturing contributors
year: 2026
title: Stable categorical two-covers from facet intersections
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategoryfacetintersections.md
claim: Common vertices of the large proper facet-intersection components or a forest of those intersections with connected facet traces give stable categorical two-covers.
strata_touched:
  - D5/S3/Topology/StableCategory/FacetIntersections/FacetIntersectionCover
  - D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/trureturing2026stablecategoryfacetintersections -->

# Stable categorical two-covers from facet intersections

## Verified locator

The Lean results establish intersection closure, the fixed-depth
criterion and the two sufficient conditions using large proper
intersections.
[Repository note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategoryfacetintersections.md)

Intersect all maximal faces containing a given nonempty face. This
closure is an order map above identity. Its image is the poset of
nonempty facet intersections. For a chosen family of facets, its
lower union is categorical in the ambient face poset precisely when
its intersection poset is categorical. At each fixed depth this
gives an exact test for a categorical cover by partitioning the
maximal faces.

For contractible realization, a full intersection poset of Krull
dimension at most three gives a stable categorical two-cover. The
closure transports the dimension-three bound. In particular, the
criterion holds in any ambient dimension when each pair of distinct
facets meets in at most three vertices. A separate two-colour
criterion forbids a monochromatic triple of facets from cutting a
nonempty proper part of the intersection of its first two facets.

Shared tetrahedra are permitted by a different criterion. Colour
the closed faces according to whether they have at least three
vertices. In the large region, consider the comparability components
of the proper intersections. If each has a common vertex, send
each proper intersection to its component's vertex and retain
the maximal faces. The result is monotone and factors through
vertices and maximal faces. The small region factors through
singletons and edges. Both have height at most two, so the
ordinary refinement gives two categorical sets at a common depth.

The large region can also be handled when its proper-intersection
comparability graph is a forest and every facet meets that graph
in an empty or connected trace. A nonisolated leaf can be deleted
after sending each maximal face whose trace is just that leaf
down to it. Its unique neighbor gives a comparable retraction.
Deleting the leaf preserves connectedness of all surviving
traces. Repetition leaves an order of height at most two.

For an example with no common vertex in the large component, take
the nine facets \(\{i,i+1,i+2,i+3,i+4\}\) for \(0\le i\le 8\).
They form a stacked four-ball. The proper closed faces with at
least three vertices form a path on eight tetrahedra and seven
triangles, and each facet's trace is a subpath. The full intersection
poset has a five-element chain \([4,4]\subsetneq[4,5]\subsetneq
[4,6]\subsetneq[4,7]\subsetneq[4,8]\).

[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Source note](mosqueraloistanaka2026stablecategory.md)
