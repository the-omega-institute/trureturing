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
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSelectorContraction
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus
  - D5/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSingletonRedistribution
  - D5/S3/Topology/StableCategory/VertexLinkNerveFactorization
  - D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift
  - D5/S3/Topology/StableCategory/TetrahedralCategoricalCover
  - D5/S3/Topology/GraphRealization/SimplyConnected
  - D5/S3/Topology/RelativeConeRigidity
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

## Heegaard carrier construction

Every closed connected PL three-manifold has a finite
triangulation \(J\) for which the face poset of the first relative
derived cone retaining \(J\) has \(\operatorname{cat}_w=1\) and
\(\operatorname{cat}_s=2\). The triangulation is chosen from a Heegaard
splitting. The upper bound for a prescribed triangulation and the
general Question 6.3 remain open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

The finite upper-bound theorem accepts a contiguity chain from one
old colour to a selector from nested faces. It enlarges the exterior
labels of that colour to these carriers in descending size and then
moves its old vertices into the exterior flags. The apex label
completes the contraction. The other old colour needs a contiguity
chain into the retained one-skeleton. Graph absorption then gives
two categorical lower sets at a common ordinary subdivision depth.
Lean verifies this criterion and the final carrier selector used to
construct its input.
[Nested-carrier criterion](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.lean)

In the PL construction, triangulate the red handlebody to strongly
collapse to a boundary graph and the blue handlebody to strongly
collapse to an interior graph. These triangulations use a disk with
bands and the ordered staircase on its product with an interval.
The half-band with gate midpoints \(y_0,y_1\) and lateral endpoints
\(x_0,x_1\) uses triangles \(x_0 y_0 x_1\) and \(y_0 y_1 x_1\).
The disk fan contributes \(c x_i y_i\) at each gate after the other
fan boundary vertices have been deleted. Delete \(x_0\) onto \(y_0\)
and then \(x_1\) onto \(y_1\). For a product slab, delete the upper
level in increasing first-coordinate order to collapse to the
lower level. Using two slabs gives the interior blue graph.

First choose an auxiliary common boundary subdivision and include
its cuts on the red boundary graph among the vertices of an iterated
derived subdivision of the red handlebody. The subdivision centres
on each edge can be prescribed recursively by medians. The induced
barycentric combinatorics preserve the collapse to that graph.
In red boundary coordinates, intersect the auxiliary subdivision
with the refined red boundary and triangulate the resulting cells
relative to the graph. This gives a common refinement that keeps
the graph simplexwise under the original PL gluing.

For a common refinement \(C\) of a boundary triangulation \(T\),
order the disjoint copies of their nonempty face posets by adding
\(p<q\) when \(p\) belongs to \(C\), \(q\) belongs to \(T\) and \(q\)
contains the least carrier of \(p\). Its order complex is a product
collar with the barycentric subdivisions at its ends. Over each
simplex of \(T\), cone the triangulated fine end and side prisms to
its coarse end barycentre. This construction agrees on the common
side prisms. Delete the fine face labels in reverse inclusion order
onto their coarse carriers. Each comparison is a chain after adding
the coarse carrier, so the deletion is dominated.

Use this collar on both sides of the common refinement. On the
blue side take the relative derived subdivision fixing the interior
graph. Its boundary is the ordinary subdivided boundary. The red
inclusion follows the red folds onto its spine, reverses the red
collar along the spine and crosses the mixed collar to the blue
boundary labels. The lifted blue collapse sends such a label, with
carrier \(t\), to a vertex of \(r(t)\) in the interior graph.
For any red simplex its spine labels are a flag, so their least
blue carriers and their \(r\)-images are nested. Precomposing each
contiguity sequence with the preceding map gives the whole-domain
chain required by the criterion. The triangulations, collar product
and Heegaard gluing are paper arguments.

For the lower bound, two distinct maximal base faces meet every
vertex. Their total intersection at that vertex is the singleton.
Indeed, another facet through the ridge opposite a different vertex
omits that different vertex. The original-vertex rigidity theorem
fixes each such vertex throughout every common-depth contiguity
chain from the retained inclusion. A category-one contraction
would identify distinct vertices. Contractibility of the relative
cone realization gives weak category one.
[Relative-cone rigidity](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/RelativeConeRigidity.lean)


### Capped compression bodies

The same exact category pair holds for a suitable triangulation
of the closed space formed by coning off each boundary component
of a compact connected PL three-manifold. In a relative
Heegaard splitting, put the original boundary on the negative
side of the red compression body. After capping, the red piece
is a union of cone blocks connected by one-handles.
[Heegaard splittings of compact three-manifolds](https://doi.org/10.1016/B978-044482432-5/50019-6)

Choose disjoint triangular attaching disks on each block surface.
Join one corner of each disk to a private centre by a star of
arcs in the surface outside the open disks. Triangulate the
surface with these triangles and edges as a subcomplex. Relative
derived subdivision keeping this subcomplex makes it full on
the retained vertices. Triangulate each handle as the staircase
of its triangle times an interval, with the selected corner least
in the triangle order. Delete the other surface vertices onto
each block apex. In each handle, delete the nonselected lower
corners onto the lower selected corner, which is the least product
vertex. Delete the nonselected upper corners onto the upper
selected corner. At that stage all remaining lower vertices have
the same first coordinate as the selected corner. At either end
the surviving incident cone faces also allow the same dominator,
since all such faces lie in the cone on the one gate triangle.
Finally delete each block apex onto the centre of its star.

The resulting graph is in the positive boundary. It uses the
surface stars outside the open gates and a lateral edge of each
handle over the selected corner. The two collars and the blue
lift therefore give the same nested carriers as before. Every
ridge of the closed triangulation has two incident facets,
including ridges through the cone points. Rigidity gives the
lower bound also in this case. The capped PL construction is a
paper proof using the same finite combinatorial Lean results.

The splitting uses the collar and primal zero- and one-handles
on the red side, and the interior dual graph on the blue side.
For a nonorientable handlebody, model the blue piece as a
disk with possibly twisted bands times an interval. Absorb a
spanning tree of its zero- and one-handle graph into one ball,
and relocate the remaining gate disks to the product rectangles
on the ball's lateral boundary. Each twist reverses a band end
while preserving the interval coordinate. The gate midpoint is
fixed and the two half-gates may be exchanged, so the same
dominated deletions apply. On red, the selected corner and
an interchange of the other two vertices realize either
attachment sign. Neither the common refinement nor the ridge
count uses orientability.


### A fixed topological cover can fail at every depth

In the first relative cone on the boundary of a four-simplex,
remove a maximal simplex with only exterior vertices, while
keeping all its proper faces. This subcomplex and the removed
simplex with its faces give a proper two-cover. Both inclusions
are nullhomotopic on realizations because the ambient space is a
cone. The first piece contains the entire retained base. A
contiguity contraction of any ordinary subdivision of that piece
would restrict to a contraction of the corresponding subdivided
base, contrary to the all-depth rigidity theorem. A transfer
argument from a topological two-cover must therefore allow the
cover to change.

### Transport across a mixed stellar refinement

A simplicial projection transports the nested-carrier certificate
when it has a simplicial section on each of the two old induced
colours. Precompose the two contiguity chains with their respective
sections and postcompose them with the projection. Project the
red carriers by direct image, which preserves inclusions and the
selected-vertex membership. The blue images still have size at
most two. The projection theorem is checked in Lean.

For an interior stellar subdivision of a mixed tetrahedron, the
only removed old face is the tetrahedron itself. Each monochromatic
induced piece therefore includes into the refined piece of the same
colour. Map the new vertex to any old corner and fix the old vertices.
These are the projection and the two sections. Thus a refined
nested-carrier certificate on these colours gives a cover on the
coarser triangulation.

The Heegaard certificate also survives refinement of a mixed
tetrahedron in the other direction. Its mixed comparison faces
have at most three vertices, because all mixed rows are single
label moves on the boundary graph. Give the new vertex either
colour and fold it onto a same-coloured corner. The fold takes
place inside its induced colour. The rest of the original
certificate retains all its comparison faces. These deductions
apply to the nested-carrier condition. The transfer of an arbitrary
stable two-cover across the inverse move remains open.

### Persistence under subdivision of the retained base

Colour a nonempty face of the old base red if it meets the old red
vertices. On the red face labels, intersection with the old red region
is order preserving and pointwise below inclusion. Lift the old chain
along this cut. The new carrier of a red label is the flag of old
carriers over its red vertices. The image of the cut lies below the
greatest member of the flag, so a final comparison gives a selector
in the new carrier. On blue, subdivide the old chain. Each image flag
has at most as many members as its largest image face, so the
graph bound survives.

Lean proves the resulting categorical two-cover for the first
relative cone on every ordinary barycentric iterate of a certified
base. Applied to the Heegaard construction above, it gives the upper
bound for those iterates. For closed three-manifolds the retained
rigidity gives equality. The general upper bound for a prescribed
triangulation remains open.
[Barmak and Minian](https://arxiv.org/abs/0907.2954) ·
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

### Simply connected three-dimensional bases

Start from any given finite simplicial complex of dimension at most
three whose realization is simply connected. Its first barycentric
subdivision has four ranks from the dimensions of the old faces.
Pairing the ranks gives two graphs. The tetrahedral refinement uses
nullhomotopies of their inclusions into the ambient realization.
A finite graph map into a simply connected space contracts by choosing
paths on vertices, extending across edges, and pasting over the
finitely many closed faces. The two graph nullhomotopies thus suffice
even for a closed base with nonzero top-dimensional homology.

Lean constructs a further ordinary subdivision of this base with two
ambient categorical vertex colours. The first relative cone over that
base has a categorical lower two-cover after one ordinary subdivision
of its face poset. For a closed connected PL three-manifold, the
retained-base rigidity gives stable category two, and the cone
realization gives weak category one. The bound on the cone that
retains the original triangulation is still open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## A uniform subdivision bound in dimension three

For every finite complex \(T\) of dimension at most three with connected
realization and every \(n\geq 0\), retain \(B=\operatorname{sd}^{4+n}T\) in
its first relative derived cone. One ordinary subdivision of the cone's
face poset admits a categorical lower two-cover. A properly four-coloured
nonempty base with connected one-skeleton admits the same bound at each
base depth \(3+n\).

The first subdivision of T gives the four face ranks. Their two pairs
give graph parameters. The tetrahedral refinement takes three ordinary
subdivisions of that base and four of each graph parameter. A vertex
at the fourth parameter depth names a nonempty face at the third
depth. The factor maps send each old colour simplex to a flag of
such faces. Their images in the third ambient subdivision are nested,
and the final vertex map selects from those images. At each subsequent
base subdivision, label a face by the first colour when it meets that
colour and by the second otherwise. The carrier construction lifts for
the first colour. With the colours swapped it also lifts on the faces
that meet the second colour, and its restriction covers those avoiding
the first. Thus both certificates persist at every later base depth.

In the relative cone, keep the two old colours and give the exterior
vertices the second colour. Trim exterior supports to the corresponding
old colour, keeping the old part fixed in every row. Both projected
regions contract to the apex by their nested carriers. The face-meeting
construction then gives two categorical lower sets at one ordinary
subdivision. Lean checks the construction on the actual relative cone.

For a closed connected PL three-manifold the subdivided base satisfies
retained-base rigidity, so the weak and stable categories of this face
poset are respectively one and two. The case retaining T itself, and
the unrestricted finite-space inequality, remain open.
[Lean theorem](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement.lean)
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Singleton carriers at the first ordinary subdivision

Use the original base and subdivide the actual relative cone face
poset once. Put a chain in the first colour if it has both a
singleton carrier and a strictly larger carrier. Cutting to the
singleton-carrier subchain gives a monotone descent with a height-two
image. In every chain of that image the singleton carrier is unique,
and each such block comes from the face poset of a two-edge path.

The complementary colour consists of the chains in those separate
blocks and the chains with no singleton carrier. Their only common
point is the singleton chain of the apex. Fold each path block to
that fixed point. In the other chains remove rank-one old supports
and exterior labels. The ranked interpolation through unions of
chains gives a fence in the actual ordinary subdivision, keeping the
largest carrier at each step of the cut. The result is the
subdivided pair poset on the bottom and old supports of rank at
least two.

Lean checks that a finite height-two factor reached by a comparison
fence on this remaining poset gives a categorical lower two-cover
of the original relative cone at a common ordinary depth. The
factor for an arbitrary three-dimensional retained base remains
open.
[Lean theorems](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSingletonRedistribution.lean)
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Vertex links constrain single-stage carrier labels

Restrict the chain colouring to the old faces that contain a fixed
vertex and are larger than its singleton. This is the double
subdivision of the old vertex link. Suppose every monochromatic
comparability component of that subposet has an old simplex
containing all its supports. Removing the vertex gives a carrier
simplex of the link for each component.

Tag the chain points by their components. A simplex of the tag
image contains at most one tag of each colour. The carrier
simplices of its tags share a nonempty face, supplied by the
smallest source chain point. On a subdivision of the tag image,
choose one vertex in each common intersection. The resulting
simplicial map composed with the tagging map is contiguous to a
supported subdivision selector of the link. Lean verifies this
factorization and the resulting homotopy domination of the link
by a complex of dimension at most one less than the number of
colours.

For two colours the parameter is a graph, so the link has zero
second homology. This rules out single-stage carrier labels on
the original base of any closed PL three-manifold, whose vertex
links are two-spheres. The passage from occurrence components
and the sphere homology application are paper deductions.
[Lean factorization](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/VertexLinkNerveFactorization.lean)
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## A fixed depth from radial selector contraction

A supported selector chooses a vertex from each nonempty face of
the relative cone. To contract the selector, first choose old
vertices whenever the old support is nonempty. In descending order
of old support cardinality, replace each such choice by the exterior
label of its whole old support. On a flag of source faces, every
previously inserted exterior label contains the old vertices that
are still present. Equal-rank comparable old supports are equal.
The union of consecutive images is therefore a face. At the end,
the exterior labels form a flag that can be joined to the apex.
Any other supported selector is contiguous to the first one, since
both choose within the largest face of every source flag.

This also contracts the composite of any simplicial parameter map
into the first ordinary subdivision with a supported selector on
one further subdivision of its parameter. For two height-two order
factors, one simultaneous refinement round supplies that extra
parameter subdivision on both colours. The face poset of the
relative cone then has a categorical lower two-cover at ordinary
depth five. The upper-base fence criterion satisfies these hypotheses
and hence has the same fixed bound.
[Lean theorems](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSelectorContraction.lean)
