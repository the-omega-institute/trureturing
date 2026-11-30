---
bibkey: trureturing2026relativeconecovers
authors: Trureturing contributors
year: 2026
title: Categorical covers of relative derived cones
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md
claim: An upper base incidence fence to singleton faces gives a stable categorical two-cover of a relative derived cone, and categorical vertex colours pass through the relative cone construction.
strata_touched:
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus
  - D5/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/trureturing2026relativeconecovers -->

# Categorical covers of relative derived cones

## Verified locator

[Canonical repository note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md)

The linked modules prove `two_cover_of_upper_base_fence` and
`two_cover_of_relative_derived_cone`.
[Upper base incidence](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition.lean) ·
[Colour transfer](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours.lean)

The relative derived realization homeomorphism splits the weights of
ordinary base faces among their old vertices and leaves exterior flags
unchanged. Its inverse exists because any point of an old face admits
barycentric coordinates on a flag of its subfaces. Thus the homeomorphism
identifies the retained subcomplex with the original base and transports
the geometric cone contraction.

In the relative derived cone, a face consists of its old part and a flag
of exterior labels containing that part. The lower-rank region projects
to the old vertices and edges. In the other region, extend a fence on old
faces with at least three vertices by sending the smaller labels to the
empty face. For a comparison of label maps, change the labels in order
of increasing cardinality so adjacent rows have a common union flag.
When all nonempty terminal images are singletons, insert the old singleton
as an exterior label, erase the old part, and adjoin the apex label.
This contracts the second region. The height-two factor theorem gives a
categorical lower two-cover at a common depth. The relative derived realization
homeomorphism supplies contractibility of the ambient cone.

For a three-dimensional base, choosing the least vertex of each triangle
gives a compression to a graph. Every tetrahedron contributes at most
its two least vertices. If the resulting graph is a forest, contract its
components before applying the upper-incidence criterion. For example,
adjoin a tetrahedron with a private vertex along every facet of a pure
two-complex and put the private vertices first in the ordering. The graph
has at most one edge at each private vertex, and all its other vertices
come from the original complex. The base can retract onto a triangulated
real projective plane and have topological category at least three. These
applications use the Lean criterion and the geometric realization of the
relative derived cone.

A second theorem assumes two categorical induced vertex colours in the
retained base. It leaves the first colour in the base and assigns all
exterior vertices to the other. Project each exterior label to its
second-colour support. Lift the given simplicial contiguity chain by
extending its rows over the cone and applying relative contiguity. Its
final image lies in the relative derived cone on a point, a two-edge path.
This gives the lower two-cover after one ordinary subdivision.

A third criterion assumes that each induced old colour is a graph and
that the red link of each blue edge has a common cone vertex. Assign an
exterior label to red precisely when its support contains a blue edge.
The edge is unique and stays the same along comparable red labels.
Enlarge the red labels by their edge's anchor and send them to that
old vertex. Project blue labels to their blue supports, which contain
at most one vertex. The blue region then maps to the old blue graph
with paths from its vertices to the cone apex. Both inclusions factor
through graphs, so the ambient cone supplies the homotopies needed by
graph absorption.

For an example, triangulate the product of an even cycle with a
triangle by the three staircase tetrahedra in each prism. Colour
the vertices by the parity of the cycle index plus the triangle index.
Every tetrahedron has two vertices of each colour, and each blue
edge has two red link edges with a common endpoint. The triangle and
tetrahedron incidence graph has a loop that traverses the cycle of
prisms. Its projection winds once around the cycle, so this base does
not have an upper-incidence fence in the retained complex. This
solid-torus cover for the four-prism triangulation is verified in Lean by
checking the twelve tetrahedra and the red anchors of the six blue edges.
The extension to every even cycle and repeated relative subdivisions is
a paper application of the colour and flag methods.
[Checked four-prism cover](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus.lean)

For a closed connected triangulated three-manifold, the triangle and
tetrahedron incidence graph is the dual one-skeleton. Its inclusion
surjects on the fundamental group. A nontrivial fundamental group
therefore obstructs an upper incidence contraction within the base.
The unrestricted relative-cone case of Question 6.3 remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Asymmetric graph transfer

One induced old colour may contract by contiguity in the retained base
while the other only needs a contiguity chain to a map into a graph.
Assign an exterior label to the graph colour whenever its old support
contains a vertex of that colour. Move those labels into old vertices
in increasing carrier size. The old anchors already moved lie in each
remaining comparable carrier, which proves contiguity on mixed faces.
Graph absorption and the contraction of the other colour give a stable
two-cover. This criterion is formalized at the first relative depth.

The dominated-deletion theorem lifts a source fold outside the retained
base, even when the dominator is old and the base is nonfull. Enlarge
carriers containing the deleted vertex in decreasing size. In the second
pass use the actual retained dominator when the erased carrier is retained.
In the third pass use the erased exterior carrier. The singleton deletion
theorem gives a separate collapse after its exterior singleton label has
already been removed. Both local statements are formalized.

The carrier-preserving lift also records the endpoint of a relative
strong collapse. An exterior label supported on an original face
\(t\) ends at an actual retained vertex of \(r(t)\), where \(r\)
is the composite of the old deletions. The nesting of the final
carrier faces follows from monotonicity of direct image under \(r\).
The theorem applies when the final induced complex is the retained
complex, including a graph that contains positive-dimensional
terminal carriers.
[Final carrier selector](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.lean)

The resulting induction gives a paper proof of the asymmetric criterion
at every positive relative depth. At each depth mark exterior vertices
whose inherited support meets the graph colour. First intersect their
carriers with the previous marked region, then lift its dominated
deletions. Lean verifies that the complement of the distinguished apex collapses
to the old base at every relative depth. In the paper argument, the
link of this apex is the corresponding ordinary subdivision of the base.

For a closed connected three-manifold with nonzero first cohomology
over an orientation field, this asymmetric hypothesis is impossible.
A degree-one class restricts to zero on the categorical old colour,
and a degree-two class restricts to zero on the graph colour. The
complements of the opposite pure-colour complexes retract to those
colours. The relative cup product then vanishes for their open cover,
contradicting Poincaré duality. This obstruction concerns the stated
criterion. The two-cover for arbitrary triangulations of these
manifolds remains open.
