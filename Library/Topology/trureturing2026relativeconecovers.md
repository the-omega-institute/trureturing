---
bibkey: trureturing2026relativeconecovers
authors: Trureturing contributors
year: 2026
title: Categorical covers of relative derived cones
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md
claim: An upper base incidence fence to singleton faces gives a stable categorical two-cover of a relative derived cone, and categorical vertex colours pass through the relative cone construction.
strata_touched:
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeMarkedUpperForest
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus
  - D5/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion
  - D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeStableCategoryOne
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundary
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment
  - D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCentralRetriangulation
  - D5/S3/Topology/StableCategory/JoinAttachments/FreudenthalTorusWinding
  - D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift
  - D5/S3/Topology/StableCategory/TetrahedralCategoricalCover
  - D5/S3/Topology/GraphRealization/SimplyConnected
  - D5/S3/Topology/RelativeConeRigidity
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/trureturing2026relativeconecovers -->

# Categorical covers of relative derived cones

## Short winding loops in the 15-vertex Freudenthal torus

The staircase triangulation of the integer lattice descends along
\(x+2y+4z\bmod 15\). In the quotient, residues 1 through 7 specify
the positive Boolean steps. The other nonzero residues specify their
negative counterparts. These steps telescope within each tetrahedron.
Lean checks the resulting finite dichotomy for every selection of old
edges. The chosen edges contain a winding triangle or quadrilateral,
or a pentagon with first winding coordinate of magnitude at least four.
Otherwise there are four unchosen edges whose consecutive pairs share
tetrahedra and whose chosen endpoints trace a winding loop.

An old-face comparison preserves the winding of such a cofacial loop.
Monotonicity places both adjacent endpoints in the image of their
common tetrahedron. In comparable comparison rows, the greater row
gives a common tetrahedral face for the four endpoint images.

For a categorical embedded subcone, a contraction can be followed
by choosing a vertex of each face in the comparison. Project an
exterior label with nonempty support to a vertex of that support.
Projected winding is constant until the actual apex first appears.
At that comparison the previous images of the affected vertex and
its two neighbours must all be exterior. If at most one old vertex
remains on the walk, the comparable supports allow a walk of length
at most five to be shortened to at most two edges. In the remaining
pentagon case, the two old vertices are adjacent. The three consecutive
exterior labels allow the walk to be shortened to an old triangle.
This bounds the magnitude of its first winding coordinate by three.
For a categorical cover of the original face poset by two lower sets,
select the old edges in the first set. If the selected edges give the
short loop, the loop's singleton faces and connecting edges all lie
in that set. If the unselected edges give the cofacial quadrilateral,
the four edges and their common upper tetrahedra lie in the second
set. At each comparison choose a vertex of the image of each edge.
The common upper tetrahedra provide the comparisons around the loop.
Both cases contradict the winding restrictions. This gives a
fixed-depth lower bound of three on the face poset of the first
relative derived cone. The finite dichotomy is verified in Lean.
The fixed-depth lower bound is the mathematical application above.
[Lean theorem](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/FreudenthalTorusWinding.lean) · [Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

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

## Prescribed cyclic stacked sphere bundles

A subcomplex and its complement among the old faces give a two-cover
criterion at ordinary depth two. Suppose the embedded relative cones
on two subcomplexes are categorical in the ambient relative cone.
Cut away supports in the first subcomplex from the complementary
region. A fence on the remaining old supports ending in the second
subcomplex lifts to the mixed faces by ranked relabelling of the
exterior flags. This contracts the complementary region. The two
categorical point regions give a categorical lower cover at depth two.
[Lean criterion](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing.lean)

For the cyclic stacked complexes of dimension \(D-1\), with \(D\ge4\)
and \(n\ge2D+1\), the first relative cone has weak category one and
stable category two. The following paper argument uses the actual
triangulation. Its facets are the cyclic windows of \(D+1\)
vertices with one interior vertex omitted. Any nonempty support of
size at most \(D-1\) fitting a window is a face. If a containing
window misses only its endpoints, shift it one step and omit the
former right endpoint. A support with two or more vertices has a
unique clockwise order inside any containing window because its
complementary gap is longer than half the circle.

Choose an even number \(k\) of consecutive blocks with pair lengths
at most \(D\) and triple lengths at least \(D\). For \(D\ge6\) take
even \(k\in[2n/D,3n/D]\). This interval has length greater than
two. The anchors \(a_j=\lfloor jn/k\rfloor\) give block sizes between
two and \(D-2\) and the stated pair and triple bounds. The same
construction works for \(D=5,n\ge12\) with even \(k\in[2n/5,n/2]\).
Use six blocks for \(12\le n\le15\), eight for \(16\le n\le19\),
and the interval length from \(n=20\) onward. At \((D,n)=(5,11)\)
take block lengths \(1,2,2,2,2,2\). For \(D=4\), take
\(k=2\lceil n/4\rceil\) blocks of length two and shorten
\(2k-n\) even-indexed blocks by one. The singleton blocks are
separated. In every case there are at least six blocks.

Let \(G\) consist of the faces of size at most \(D-2\) in one block or
two consecutive blocks, and let \(C\) be the graph of consecutive
anchors. Moving old vertices of \(G\) to their anchors one at a time
uses at most \(D-1\) vertices in two adjacent blocks in each
comparison. The endpoint lies in \(C\). On even anchors use singleton
carriers and on odd anchors use the triples with the two neighboring
anchors. Their spans are at most \(D\) and the carriers nest on each
edge. Pull these carriers back under the fold to make the embedded
relative cone of \(G\) categorical. They also apply directly to \(C\).

The minimal old supports outside \(G\) are the edges between
nonconsecutive blocks and the \((D-1)\)-vertex faces contained in an
adjacent pair. For each such support \(e\), take \(B(e)\) to be the
anchor of its rightmost vertex. On a crossing edge take \(A(e)\) to
be the rightmost vertex. On a larger generator take \(A(e)=B(e)\) if
the anchor lies in \(e\), and the rightmost vertex otherwise. Extend
both rows to a face by taking all corresponding values on its
contained generators.

A facet window crosses two or three block boundaries. With two
boundaries, crossing values end in the last block. A large generator
ending in the middle block contributes its anchor alone unless it
omits that anchor. In the latter case it fills the first two blocks
except that point, so these blocks have total length \(D\) and the
window begins at the first anchor. The last block then contributes
its anchor only. Thus the union in the final two blocks has size
at most \(D-1\) and \(B\) uses consecutive anchors. With three
boundaries and no singleton blocks, a large generator in the first
two blocks would leave only one facet vertex for the last two
blocks, each of which has a facet vertex. All values are therefore
in the final two blocks. These contain at most \(D-2\) facet vertices,
and at most one of their two anchors was omitted.

For the singleton case \((5,11)\), change \(B(e)\) to the singleton
anchor when \(e\) consists of the two full blocks immediately before
it. For \(D=4\), make the same change when \(e\) is the consecutive
triangle consisting of a two-vertex block before a singleton and
the last vertex of the preceding block. In both cases write
\(e=[u,u+D-2]\), with singleton anchor \(x=u+D-1\) and next
anchor \(y=u+D\). The only facets containing \(e\) are
\(e\cup\{u-2\}\) and \(e\cup\{y\}\). The corresponding union rows
are contained in \(\{u+2,u+3,x\}\) and \(\{u+2,x,y\}\) for
\(D=5\), or \(\{u+1,u+2,x\}\) and \(\{u+1,x,y\}\) for \(D=4\).
The endpoints are consecutive anchor pairs. The other four-block
windows have no early large generator and their final portions,
including their anchors, have at most \(D-1\) vertices.

The rows are nonempty and monotone. They give the comparisons
\(s\supseteq A(s)\subseteq A(s)\cup B(s)\supseteq B(s)\), with
the last face in \(C\), so the criterion gives the depth-two cover.
Each old ridge has two incident facets. This follows by counting
the possible omissions in its containing windows, of which there
are one, two or three according as its span is \(D,D-1,D-2\).
Consequently no old vertex is dominated. Retained-base rigidity
gives the stable lower bound, and the cone realization gives weak
category one.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Bagchi–Datta](https://arxiv.org/abs/math/0610829v4)

The same paper proof covers iterated facet connected sums at aligned
facets. Let \(L=\lfloor D/2\rfloor\). Start a joining window at an even
anchor, take three successive blocks of length \(L\), and omit the
vertex immediately after the first anchor. Use the order-preserving
identification of the joining facets and use partitions with no
singleton block in dimension four. The seam contains the two even
singleton carriers and the middle anchor with its triple carrier.
Each block fold and each old complement row on the seam agrees
across the identification. Their comparison faces have at most
\(D-1\) vertices, so deleting the joining facets preserves the
witnesses. They agree on the whole retained boundary and therefore
glue. The same restrictions hold on every surviving aligned facet.
This gives depth-two covers and exact stable category two for
prescribed connected sums with arbitrarily large free fundamental
group rank, by taking sufficiently large cyclic models.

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

## Dominated deletions of the retained base

A dominated vertex of the original base can be removed from the
relative cone by three passes. First enlarge the exterior supports
that contain the vertex without its dominator, from largest to
smallest. Fold the old vertex onto its dominator, then erase the old
vertex from the remaining exterior supports, from smallest to
largest. For the Lean proof, conditionally adjoining the dominator
and then erasing the old vertex gives the corresponding comparison
fences on the augmented face labels and hence on the mixed faces.
The resulting order retraction preserves the available categorical
lower cover sizes at every ordinary subdivision depth.

If a supported deletion sequence ends at a base of dimension at
most two, the original relative cone has a categorical lower
two-cover. If the terminal base is nonempty and has neither
dominated nor isolated vertices, two is the exact stable category.
The lower bound uses two distinct original vertices fixed by the
incident maximal faces at every subdivision depth. The ambient
realization remains contractible, so the weak category is one.
This proves the inequality of Question 6.3 for this family of
original-base cones, including bases of higher dimension.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## When the stable category is one

The first relative derived cone retaining a finite base has stable
category one exactly when dominated base deletions can leave a
discrete complex. Equivalently, every connected component of the
base is strongly collapsible. A successful deletion sequence
already gives a categorical one-cover at ordinary depth zero.

For the converse, reduce to a terminal base by dominated deletions.
Intersect its old supports and exterior labels with the vertices
incident to an edge. When this erases an isolated old singleton,
add the actual apex label to keep the resulting face nonempty.
This is an order retraction, so a one-cover transfers at the same
ordinary subdivision depth. A surviving edge would give two rigid
vertices in the retained nonisolated base, contradicting that cover.
For a discrete terminal base the original old supports are
singletons, which move into the exterior flags and then to the apex.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Marked faces and a forest of upper incidences

On a finite base of dimension at most three, form the graph whose
vertices are the triangles and tetrahedra and whose edges are their
incidences. Mark any collection of triangles or tetrahedra whose
deletion leaves a forest. Suppose each mark is contained in an old
face and the distinct containing faces meet in at most one vertex.
The first relative derived cone on this original base then admits a
stable categorical lower two-cover.

One colour sends its faces to old supports, then sends each edge
contained in a marked block to that block. The resulting image has
height at most two. The other colour projects to the augmented
unmarked incidence poset. Leaf folds of its forest lift through
the exterior flags. The representative of each component can be
moved into the pure exterior, and those faces contract to the apex.
The hypotheses allow a mark to break a cycle of tetrahedra joined
along triangles. The containing faces and the marks may be empty.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Original cyclic four-polytope boundaries

For a pure ordered three-dimensional base, the least pairs of its
tetrahedra generate a graph. Dropping the two greatest vertices from
a triangle or tetrahedron is a nonempty monotone cut into this graph.
A contiguity contraction of the graph within the retained base lifts
to a comparison fence on high supports. The upper-incidence
criterion then gives a stable two-cover of the relative cone.

In the cyclic four-polytope on at least five moment-curve vertices,
each facet is the union of two disjoint edges of the cycle in
moment-curve order. This description follows by taking the signs
of the degree-four polynomial vanishing at the four facet
parameters. The least pair of a facet either contains the first
vertex or is a consecutive cyclic edge. In the latter case an edge
from the first vertex to a cyclic neighbour disjoint from the pair
completes it to a tetrahedron. Thus adjoining the first vertex and
then descending to its singleton contracts the selected graph.

Lean verifies the exact weak and stable categories for the abstract
cyclic facet complex with the original base. The weak category is
one. The stable category is two since any pair of distinct old
vertices can be separated by a facet containing one of them, and
every old vertex is nonisolated. The geometric identification with
the moment-curve boundary uses the polynomial argument.

The least-pair contiguity criterion also gives a paper extension
through any finite sequence of stellar subdivisions of tetrahedral
facets. Place the new vertex first in the order at each step. The
new selected edges use the new vertex and one of the two preceding
least vertices of that tetrahedron. Sending the new vertex to the
lesser of that pair folds the selected graph into the preceding
one. Each fold uses only triangles, which remain after later
tetrahedral stellar subdivisions. The base remains a
three-sphere, so a categorical one-cover is excluded by the
category-one classification.
[Lean theorems](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundary.lean)
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

### Gale boundaries in all dimensions

The facet exchange works for every cyclic polytope of dimension
at least three. In even dimension the facets consist of disjoint
cycle edges. A facet omitting the first vertex uses only linear
edges. Exchange its greatest pair for the wrap edge. In odd
dimension the facets use one extremal vertex and disjoint linear
edges. A facet omitting the first vertex uses the last endpoint,
which can be exchanged for the first while keeping the other pairs.
Thus adjoining the first vertex to each facet trimmed by deleting
its two greatest vertices gives an old face in both cases.

Lean verifies the resulting stable categorical two-cover for both
abstract Gale families. The moment-curve identification and the
stable category-one obstruction use the geometric facet description
and spherical homology. The same paper argument extends the result
through stellar subdivisions of top facets. The trimmed simplices
have codimension at least two, so contiguity after splitting into
single-vertex changes uses only proper faces of the old facets.
[Lean theorems](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundaryUniform.lean)

## Compressed faces across facet connected sums

In a pure ordered complex whose facets have size \(D\), let the
compressed complex be generated by the facets with their two
largest vertices deleted. Its ambient contiguity contraction
gives the upper-base fence. In a connected sum along a facet
\(F\), put every new child vertex before the old vertices. A child
compression can retain a vertex of \(F\) only when that vertex
has two larger witnesses in \(F\). The child fold can therefore
fix the interface and end in the parent compression of \(F\).
The parent contraction survives deletion of \(F\). Change its
source vertices one at a time so each comparison uses at most
\(D-1\) vertices.

Lean proves this attachment theorem and its exact stable category
two conclusion under the stated purity and ridge hypotheses. It
also constructs the child fold for a graph joined to a simplex
boundary when the attachment edge consists of the two greatest
vertices of the facet. In this case the root absent from the
simplex part moves first to an endpoint of the edge, then into
the compressed interface. The intermediate move uses the fact
that each retained child compression misses a vertex of the
simplex part of the gluing facet.

The paper construction handles arbitrary facet identifications
for simplex boundaries, joins of simplex boundaries, and joins
of a polygon boundary with a simplex boundary. Iterating these
attachments gives weak category one and stable category two on
the prescribed sphere triangulations. The prime constituents
can include arbitrarily many blocks with \(g_2=1\). The invariant
\(g_2\) adds under facet connected sum.
[Lean theorems](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.lean) ·
[Nevo–Novinsky](https://arxiv.org/abs/0804.1813v2)

## Prescribed sphere triangulations with small second g-number

For a connected homology sphere of dimension \(D-1\ge3\) with
\(g_2=f_1-Df_0+\binom{D+1}{2}\le2\), the first relative cone on
the given triangulation has weak category one and stable category
two. This paper argument uses the structure theorems of Nevo and
Novinsky and of Zheng. Positive-degree homology gives the lower
bound. The upper bound uses compressed facet contractions in
all cases of the classification.

Stacking and facet connected sums use the preceding attachment
construction. A suspension factor can be put last in the vertex
order, so each compressed facet can be joined to one fixed pole.
For a ridge subdivision of a join of two factors, primeness forces
each preceding stack to contain the ridge. The modified region is
the join of the ridge boundary and a path between the original link
vertices. Fold the new path vertices to the least old vertex of the
ridge in the factor containing those endpoints. The compressed
images return to the old join, and its contraction uses too few
vertices in the other factor to contain the deleted ridge.

For a central retriangulation of three stacked facets, each interior
facet of the preceding stacked ball must contain one of the two
interior ridges of the patch. Otherwise it remains a missing facet
in the prime result. In the dual tree the facets around either
ridge form a path. The paths share their initial simplex supporting
the central facet, and their edges exhaust the tree. Write \(T\)
for the common intersection of the two ridges, \(z\) for the
opposite vertex of that simplex and \(x\) for the central vertex.
Order the fresh vertices first, then \(T\), then \(z\) and the two
remaining core vertices. Compressed arm faces have their old part
in \(T\). They fold inside the join of their arm edge with \(T\),
while the central comparison lies in \(\{x\}\cup T\). The entire
image then contracts inside \(T\cup\{z\}\).

Lean checks the compressed contraction and the stable two-cover
for the explicit core, central and arm facet forms in the last
case. The reduction from the structural classification, the ridge
path construction in the two-factor joins and the full small-
\(g_2\) theorem are paper arguments.
[Lean theorem](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCentralRetriangulation.lean) ·
[Nevo–Novinsky](https://arxiv.org/abs/0804.1813v2) ·
[Zheng](https://arxiv.org/abs/1607.05757v2)
