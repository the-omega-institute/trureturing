---
bibkey: omega2026torussharedside
authors: The Omega Institute
year: 2026
title: Seven nonflat neighbour edges in the twenty-two-vertex cup-product problem
doi: null
url: https://github.com/the-omega-institute/trureturing-requests/issues/1120
claim: The marked-degree-fourteen shared-side branch with three active ordinary components is excluded in both ordinary placements.
strata_touched: []
license: citation-only
triage: anchor
---

# Seven nonflat neighbour edges in the twenty-two-vertex cup-product problem

The following restrictions concern a finite simplicial complex on
twenty-two vertices with a nonzero rational fourfold cup product
of degree-one classes. The standing hypotheses are marked degree
fourteen, exterior period rank four and a nonflat degree-seven
root with seven nonflat edges among its neighbours. The proofs
use signed localization, rational exterior boundary rank and the
corrected areas of coherent cone cycles. [Background on the vertex bound](leelimnevo2026minimumtorus.md)

## Reverse cap when all actual neighbour triangles are flat

Delete a set of bare exterior edges and write \(U\) for the
retained period image. A scalar direction annihilating \(U\)
gives weights on the deleted edges. The original forward
localizations have zero period, so the weights annihilate
the signed nonflat coefficient rows of the reverse links.
The same weights sum their polygon areas to the contraction.
Only differences of lifted circuit areas with the same total
signed coefficients can contribute.

At boundary rank eight on the complete exterior graph with
localization homology rank three, four bare edges force the
projected neighbour circuit space to have rank at least two.
On a single signed unit word there are at most two cyclic
orders of its nonflat paths. The cancellation leaves at most
one area direction, while the contraction has rank at least two.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7496003079)

Three bare edges already force rank at least two. The two cyclic
orders of a single signed word require four different exterior
endpoints. Four nonflat steps would confine all other charts to
one triangle circuit and force their cap areas to cancel. With
three nonflat steps the word is a matching. Its three localizations
must each connect the endpoints of the two used bare edges by two
paths. The two direct connections each work for one chart at most.
Nine-label injectivity allows each exterior vertex outside the four
endpoints to serve only one of the other paths. Four such paths
are required, and only three vertices are available.

[Three-edge proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7497068664)

With five bare edges, the projected neighbour circuit space
has rank three. A hypothetical relation plane would have to
supply four distinct signed circuit and area pairs. The exact
test checks 4,083 planes of sufficient area rank. Potentials
of distinct pairs cannot agree at an exterior endpoint for any
period quotient retaining that rank. Four pairs would require
eight exterior endpoints.

[Five-edge proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7496305934)

With exactly five bare edges and localization rank three,
a retained period line is impossible. The rank-eight census
checks all 13,850,146 circuit-generated kernels with that
retained dimension. The area test leaves 19,088 candidates
in 520 closure representatives. For every one, each circuit
type set supplying the required area has four pairwise
incompatible types. They need eight actual neighbour labels.
The independent replay covers all raw area survivors.

[Five-bare retained-line proof, independent review and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7499741679)

The nonbare exterior graph is connected. If it were disconnected,
all eight independent actual triangle boundaries would lie on six
labels. Their period image would lie in a plane, giving the one-label
area cancellation. Connectedness leaves at most seven bare edges.
At equality the nonbare cycle space consists of boundaries, so its
edge periods can be gauged to zero. The forward cap then has zero
exterior filling area. Its signed weights annihilate the bare words,
so the exterior circuit lifts must supply a three-dimensional area
fibre. The six-marked-edge test leaves 46 candidate planes, each with
five mutually incompatible types. They would need ten neighbour
labels. Thus all seven bare periods are nonzero, and the line and
plane exclusions force full three-dimensional circuit-word spaces
on both sides.

[Seven-bare-edge proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7497160651)

The seven-bare case is excluded. On each of its 38 connected
exterior supports, three signed circuit words generate the full
period kernel of the participating exterior circuits. The exact
replay covers 4,709,182 kernels. The area-rank condition leaves
14,350 and the actual endpoint incompatibilities leave 388.
For each remaining set of circuit lifts the wedge annihilator
of the zero-word area space requires four period directions.
It therefore cannot be contained in the exterior square of the
supporting three-plane of the triple. This leaves at most six
bare edges at exterior boundary rank eight.

[Complete seven-bare-edge exclusion and independent audit](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7497814935)

With exactly six bare exterior edges, the retained period image
\(U\) is a line contained in the supporting three-plane \(W\).
A zero retained image would force a rank-three area fibre on at
most six marks, which the forward-cap endpoint test excludes.
If \(U\) were outside \(W\), projection to \(V/U\) would preserve
the entire three-dimensional contraction image. The line and
plane cases force six projected nonzero marks and three independent
participating word directions. The exact three-plane test covers
837,479 kernels on 41 marked graphs. The remaining 309 endpoint
candidates have no allowed type set with the required area fibre.

[Six-bare-edge period restriction and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7498469489)

When the localization classes have rank three, the remaining
six-bare case is excluded. The exact rational period census
checks 67,640,349 circuit-generated kernels on 294 connected
exterior closure representatives. Of these, 273,876 nonzero
retained-line candidates pass the area test. Every possible
circuit type set supplying the required area includes four
pairwise incompatible types. Each type needs two actual
neighbour endpoints, so the four require eight distinct labels.
The endpoint test accounts for every circuit representative of
each lift and includes subsets whose class span has lower rank.

[Six-bare-edge exclusion, independent audit and portable replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7499093054)

### Boundary rank eight with flat actual neighbour triangles

Under the standing hypotheses, if all actual neighbour triangles
are flat, the exterior triangle-boundary rank differs from eight.
Complete the exterior graph by adding edges without triangles
and extend the detecting cocycles by zero on the new edges.
The original detecting cycle and chart classes embed, and the
boundary and period ranks are preserved.

Let \(K_0\) be the span of the zero-period simple exterior circuit
classes. With the complete graph at boundary rank eight, the
period kernel has dimension three and the original chart classes
have rank at least two. If \(\dim K_0=2\), saturation gives a
potential in the five-dimensional quotient by \(K_0\) on every
union of circuits supported at one actual apex. The corrected
area condition retains 38,365 of 21,783,247 planes. Every allowed
type set with the required area has four pairwise incompatible
types, requiring eight apex labels.

If \(\dim K_0=3\), the area and endpoint screens leave five of
562,228,771 kernels over closures with zero through five bare
edges. The signed cap forces the span of the seven original
chart lifts to have dimension at least the chart class rank
plus three. Retaining distinct original chart slots and testing
simultaneous potentials at their endpoints excludes all five
kernels. The six-bare census applies to the full circuit kernel
at either chart rank because the rank-eight one-apex comparison
forces a zero corrected area on every bounding chain there.
The seven-bare exclusion uses the participating constituent
words, whose rank must be three. Together these cases exclude
boundary rank eight at both original chart ranks.

[Proof, independent reviews and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7500306849)

### Exterior boundary rank at most seven with flat actual neighbour triangles

With seven nonflat neighbour edges and flat actual neighbour
triangles, the original chart class span has rank at least two.
The exterior first Betti number is therefore at least six.
Boundary rank nine forces the complete exterior graph, and its
two-dimensional period kernel is generated by simple circuits.

A coherent bounding chart with nonzero corrected area would
produce an eight-vertex torus with one universal apex. Its
exterior puncture has seventeen edges and nine independent
face boundaries. Six exterior triangle closures admit this
carrier. Outside those closures, the corrected area and common
potential tests exclude all 62,362 area survivors among
14,265,364 period planes. In the six exceptional closures,
the exact replay includes the class-zero constituents and
retains the five distinct original chart slots.

At a bare exterior edge, the reverse link is a signed cycle on
the neighbours. The actual endpoint translations rule out a
necessary closing edge in each of the final two period planes.
The rank-eight and rank-nine exclusions give exterior boundary
rank at most seven under these hypotheses. At equality the
exterior graph is complete and each triangle boundary with zero
period is already in the boundary space. Adding an independent
such triangle, or filling a missing edge with a free triangle,
would otherwise raise the boundary rank to eight.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7500942957)

### A rank-seven exterior needs at least three independent zero-period circuit classes

Suppose the classes of all zero-period simple exterior circuits
span a plane. Every circuit in the union of charts at one actual
apex has zero period. The quotient by that plane therefore already
admits a common potential on the union. In its six-dimensional
period space, the rank-seven one-apex incidence bound forces every
bounding constituent to have zero corrected area. The forward
cap requires a three-dimensional zero-class area fibre.

Every nonzero triangle class has nonzero period at boundary rank
seven. The exact area screen includes all 21,678,931 circuit planes
on 982 exterior closures and takes this triangle restriction into
account. Each of the 10,236 area survivors requires four mutually
incompatible types with two different hosts per type. Seven
neighbour labels cannot supply those eight hosts. The saturated
circuit span at boundary rank seven thus has dimension three or four.

[Proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7501414963)

### Boundary rank seven forces the simple-circuit span to fill the period kernel

If the zero-period simple circuit classes span a three-space,
the quotient by that space already integrates the common potential
at every actual neighbour apex. The rank-seven incidence bound
makes the coherent lift graph inject into its class space there.
The cap requires a zero-class area fibre of dimension at least
three in the five-dimensional quotient.

The exact area census checks 1,049,310,035 circuit-generated
three-spaces over the 982 exterior closures. Every one of the
2,392,384 area candidates fails the endpoint test. The independent
replay retains every area-feasible subset without four pairwise
incompatible types and finds zero survivors. With the plane
exclusion, this forces the saturated simple-circuit span to have
dimension four at boundary rank seven.

[Proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7502034338)

### Every coherent exterior support has cycle-image rank at most two

At exterior boundary rank seven, a coherent graph with at least
three independent cycle classes yields three independent fundamental
circuits. Retaining their forest paths and chords and deleting
bridges gives a witness on at most nine edges. One more simple circuit
extends its class span to the four-dimensional period kernel.

The census enumerates 408,447 witness three-spaces over the 982
exterior triangle closures. Of the 6,859,151 triangle-free extensions
counted with repeats, 81,662 distinct kernels pass the initial area
rank test. Every area-feasible subset of their circuit lifts contains
four pairwise incompatible types. Each type needs two actual hosts
and four incompatible types need eight hosts. The replay retains all
circuit representatives and has zero fallbacks. In particular, each
actual neighbour apex has cycle-image rank at most two.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7502774326)

### The original chart classes have rank three

At exterior boundary rank seven, chart-class rank two would require
five independent lifts on a triangle and two isolated edges. The
one-apex lift planes at the two endpoints of each triangle slot
intersect in its lift line. Thus each triangle lift has a single
simple-circuit representative up to scale. The presieve leaves 24
class planes. For any isolated support image \(S\), quotient
the exterior homology by the sum of the triangle class plane and
\(S\). Two coherent circuit lifts with independent classes in \(S\)
determine the isolated lift line by cancelling their classes modulo
the triangle plane. For each of the 15,726 coherent pairs in the
replay, this line adds zero rank to every corresponding independent
triangle triple. A separate rational replay rebuilds the exterior
quotients and agrees on all 24 planes.

The remaining rank-seven configuration would have six independent original
lifts on a pentagon and one isolated edge. Every pentagon slot has
support image of rank one by the same intersection of local lift
planes. The isolated support has rank two.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7502972085)

### The pentagon excludes exterior boundary rank seven

Choose a simple circuit from each of the five rank-one pentagon
supports. Their corrected lifts are independent. Consecutive
circuits have independent classes and their union has homology
image equal to the plane of those classes. Some consecutive
triple spans the three-dimensional chart class space \(R\), since
consecutive class planes would otherwise all coincide.

Quotienting exterior homology by \(R\) already makes each
consecutive union coherent. Independence of the five true lifts
requires independence in this quotient. The complete enumeration
of the 982 exterior triangle closures tests 12,314,288
three-spaces seeded by consecutive compatible triples. It finds
17,915 ways to close an independent four-circuit path and no
five-cycle of class rank three and lift rank five.

Together with the rank-eight and rank-nine exclusions, this gives
exterior boundary rank at most six under the standing hypotheses
with flat actual neighbour triangles.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7503732099)

### Boundary rank six requires an apex of cycle-image rank at least three

At exterior boundary rank six the homology has dimension nine.
The universal area and endpoint tests exclude selected support
spans of dimension two or three. Across the 366 exterior triangle
closures they exclude all 1,979 plane candidates and all 832,952
three-space candidates that pass the area test.

If each apex has cycle-image rank at most two, the host count
forces the selected support span to have dimension four. The
independent chart slots form a triangle with two isolated edges
or a pentagon with one isolated edge. The exact pentagon replay
finds no five independent lifts of class rank three. The triangle
replay leaves five class planes, and an independent rational
replay excludes every isolated support extension on those planes.

[Proof and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7504301285)

### Boundary rank six forces five-dimensional actual support span

Let $S$ be the span in exterior homology of the cycle images of all
actual apex supports. The period kernel has dimension five and
contains $S$. If $S$ has dimension four, a spanning forest and
three independent chords at a rank-three apex give a graph whose
cycle image is a three-space in $S$. One simple circuit direction
extends this image to $S$. Every actual apex support is coherent
over the five-dimensional quotient $H/S$.

The necessary area fibre has rank at least three in this quotient.
Among the eligible lifts, four pairwise incompatible types would
require eight distinct neighbour hosts on seven labels. The exact
replay tests 10,269,462 extensions counting repeats over all 366
exterior closures. The area screen retains 49,248 distinct
four-spaces, and the endpoint search excludes them all. A separate
rational implementation checks the first closure and all 52 area
candidates of the three-closure pilot. The earlier smaller-span
exclusions now force $S$ to equal the five-dimensional period kernel.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7504724788)

### Boundary rank six forces maximum apex cycle-image rank three

An apex of cycle-image rank at least four yields a spanning forest
and four chords with independent exterior homology classes. The
resulting cycle space injects into exterior homology. Its graph
after bridge removal is triangle-free and uses six or seven labels.
The exact witness enumeration gives 2,611 labelled graphs. Their
projected four-spaces extend by one circuit direction to the full
five-dimensional period kernel.

The exact replay checks 214,229 distinct kernels across 366
exterior closures. Of those, 2,030 pass the wedge-pairing area
test and all fail the two-host test. An independent rational
replay checks 848 kernels across three complete closures. The
lower-rank exclusions give maximum apex cycle-image rank exactly three.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7504845928)

### Two-apex area bound and the remaining chart graphs

On the intersection of any two apex cycle images, the difference of
the corrected area maps has rank at most one. Any nonzero image is
generated by a decomposable bivector. The comparison uses two cones
and six exterior triangles on nine vertices. A carrier of two
independent bivectors would have at least 23 faces by the sum of
link ranks and at most 22 by exterior edge incidences.

For a basis of $m$ chart lifts with class rank $r$, the union of two
stars covers at most $r+1$ selected chart edges. Each host has
degree at most $\min(r,3)$. There are respectively 1, 8, 23 and 2
graph orbits at $(m,r)=(5,2),(6,3),(7,4),(7,3)$. This constrains
the remaining five-dimensional support span with local maximum three.

[Proof and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7504891865)

### Exterior boundary rank at least three

A comparison complex on seven ordinary labels and three pairwise
nonadjacent apices, with at most two triangles avoiding the apices,
has toral area image of rank at most one. With at most two apices,
the image vanishes by Euler characteristic and edge incidences.
For three apices, a face-minimal carrier of two independent areas
would have ten vertices and twenty-six faces. The four avoidable
ordinary labels have cyclic links. Repeated avoidance lines force
exterior degree three by the sixteen-face lower bound on eight
vertices, and singleton avoidance lines have at most three
possible ordinary neighbours. Their cyclic links therefore
alternate, forcing both exterior triangles onto the same three labels.

At exterior boundary rank at most two, select independent chart
lifts. The vanishing for two apices makes every union of two stars
class independent. The area requirement forces seven independent
lifts of class rank four, with graph a seven-cycle or a disjoint
triangle and square. Three independent hosts cover six slots in
either graph. Their class relations give two independent toral
areas in the same three-apex comparison, a contradiction.

[Proof, independent review and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7505639817)

### Four neighbour periods and exclusion of boundary rank three

If the neighbour periods span at most three dimensions, a
detecting direction vanishes on the mark together with its seven
neighbours in the chosen block. The complementary block with the
exterior carries a detecting triple. Its three independent
matching periods make the associated localizations individually
bounding, so the common-line bound for their corrected cone
areas contradicts the rank-three contraction.

Thus the neighbour periods span four dimensions. The signed
boundary identity bounds the class rank by three, and the triple
radical supplies a nonzero relation among the seven corrected
lifts. With at most six independent lifts, the two-star bound
leaves one chart graph with five lifts of class rank two and
eight graphs with six lifts of class rank three. At exterior
boundary rank at most three, the two-apex incidence bound makes
the area difference vanish, so a union of two stars covers at
most the class rank in independent slots. Every remaining chart
graph violates this sharper bound.

[Proof, independent review and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7505986095)

### Boundary rank four is excluded

Fix a common basis of four exterior triangles for the two-apex
comparisons. Every nonzero comparison has an eight- or nine-vertex
torus carrier using all four triangles, with a Hamiltonian link at
each apex. Fix an apex shared by two carriers. The ordinary graph
of either carrier is the union of its link at the shared apex and
the edges of the four exterior triangles. Any other ordinary edge
could occur in only one face, at the opposite apex.

Subtract the coboundary of the shared spoke potential from the
ordinary period cochain. This makes both links zero. Each edge of
the four triangles closes to a cycle by a path in either link, so
the two ordinary graphs have identical period spans. Attaching the
two apex disks gives a surjection on torus first homology from the
ordinary part. Each carrier therefore has the same two-dimensional
period plane and the same area line. An independent exact replay of
the nine face patterns and 30 labelled carrier types also verifies
this common line property.

An apex whose selected degree equals the chart class rank gives
three independent areas by subtracting the class expression on
its star from each of the three other slots. This contradicts the
common line. The only remaining graph has six slots, class rank
three and maximum degree two. At least five vertices have degree
two, and the complement on those vertices is connected. Each
complement edge gives a nonzero two-star area. Connectivity
propagates one line through all such comparisons. Injectivity of
the corrected area map on class relations forces that line's
relation to be supported on the intersection of their two-star
unions. The intersection contains at most one slot, whose class
is nonzero. This excludes the remaining graph.

[Proof, exact replay and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7506632845)

### Boundary rank five is excluded

Use the same basis of five exterior faces in all two-apex
comparisons. A face-minimal detecting carrier is a torus using
four exterior faces, a torus with five exterior faces missing one apex spoke,
or a carrier with five exterior faces and one spoke of face degree four.
In the last case pair its face sides by the two cycles of the
branching apex link and split vertices by link components.
The resulting surface is connected, and its fundamental class
maps to the original cycle. If the vertex count increases by
\(k\), its Euler characteristic is \(k-1\). The branching apex
splits and the nonzero toral image forces \(k=1\), so the surface
is a torus and the other apex has connected link.

For two carriers sharing an apex, quotient the exterior cycle
space by the five face boundaries, all cycles of the union of
the shared links and the cycles of each opposite link. The
actual cochain kills all of these cycles. The ordinary cycle
spaces surject onto the normalized carrier homologies after
attaching their apex disks, so their projected two-planes
determine the two area lines whenever both areas are nonzero.

The exact rational check covers all 97 exterior closure orbits
and 45,760 assignments of a shared apex to two distinct carriers
whose exterior faces fit in a common independent basis. Independent
boundary-matrix computations find 4,601 assignments in which both
period planes have rank two. Their joint rank is two in every
case, and identical carrier types already have the same period
plane. Thus all nonzero two-star areas incident to one apex
have a common line. The chart graph argument at rank four
excludes such a line. This completes the exterior-boundary-rank
exclusions in the seven-edge flat-neighbour branch.

[Proof, independent replay and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7506815266)

### Boundary rank six is excluded

The actual cycle images span the five-dimensional period kernel.
A coherent rank-three apex support gives three independent
fundamental circuits after bridge removal. Extend its image by
every projective two-plane generated by quotient circuit
directions. Each preimage gives every eligible circuit ray in
that kernel, and the exact replay retains every representative.

Across 366 exterior closures, the exact area screen checks
500,318,706 extensions counting repeats and retains 8,136,766
distinct candidates counted per closure. All fail the two-host
test, with zero arithmetic fallbacks. An independent rational
replay verifies the graph witnesses, selected complete quotient
extensions and their endpoint searches. The boundary-rank-four and rank-five exclusions above
complete the flat-neighbour branch.

[Proof, exact replay and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7506046773)

If a period coloop has a coordinate direction outside the triple
radical, deleting its endpoints leaves at least five nonflat
neighbour edges. All four bare edges of its universal punctured
torus are transverse to the puncture period plane. On three
complementary nonflat edges the reverse cap cancels. On four,
the polygon and puncture tables force a matching of three
used bare edges. If the coloop period lies in the triple
support, the nine-vertex restriction contradicts injectivity.
Otherwise a second bounding chart has nonzero defect and
supplies a third constant spoke family. All reverse links
then lie on four labels, where the surviving circuit patterns
have zero area.

[Coloop proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7496037947)

## At most two actual nonflat neighbour triangles at seven edges

At marked degree fourteen with exterior period rank four, let a
nonflat degree-seven root have exactly seven nonflat edges among its
neighbours. Its induced neighbour complex contains at most two actual
nonflat triangles.

The actual triangle rows have rank at most two. Three dependent rows
would force three equal-period spokes with flat sides between the
leaves. At their common apex the signed sum of the original spoke
localizations is a closed coherent cone. The sum and the four other
localizations give five periods with one relation. The exterior
homology classes of the five cone links are proportional to the
coefficients of this relation. Their common class is nonzero, which
bounds the exterior boundary rank by ten.

The active cones form either four overlap components or three with
a nonzero bounding defect at an inactive apex. The four-component
case uses the signed reverse-link transfer. A bounding defect at
the common star apex is excluded by the reverse six-cycle. For an
ordinary defect the signed puncture equations exclude spanning rank
nine, spanning rank ten, and a nine-face puncture with one additional
independent exterior boundary. The six-label planar carrier is
excluded by the signed area correction at the omitted label.

[Complete proof and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7467261683)

### Boundary rank at least six at seven nonflat edges

For one actual nonflat neighbour triangle, the cyclic side
localizations have the same exterior boundary. Differences
of two sides are closed and coherent at their common endpoint.
The resulting six effective periods span rank four when the
triangle has two nonflat sides or a rank-two period plane. The
signed cap gives class rank at most two and at least three
independent corrected areas. Each difference has one certified
host, and each ordinary slot has two. If the class rank is two,
five independent slots require at least eight host incidences
on seven labels. Thus one star spans the class space. If the
class rank is one, any occupied star spans it. This gives
independent two-apex areas through the same apex, contrary to
the shared-apex bound at exterior boundary rank at most five.
For a collinear three-side triangle, restrict the cap to the
annihilator of its line. The remaining ordinary slots have
class rank at most one and generate at least two independent
areas, giving the same contradiction.

For two actual nonflat triangles sharing a nonflat edge, kill
its period and place its endpoints first. Each triangle supplies
at most one closed difference from its two unshared sides.
The effective period rank is three with at most four slots.
If the nonflat sides are disjoint, the compatible local orders
and annihilator restrictions give five effective slots of rank
four, or at most three of rank three after killing a collinear
three-side triangle. In the case of a collinear three-side
triangle with a disjoint two-side triangle, killing both lines
already forces class rank zero and a nonzero corrected area.
In every case the class rank is at most one and the correction
forces the same one-apex or shared-apex contradiction.

The at-most-two-triangle bound and the flat-neighbour exclusion
therefore restrict the remaining seven-edge case to one or two
actual nonflat triangles and exterior boundary rank at least six.

[Proof, independent review and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7507135686)

### A unique full-side nonflat triangle at boundary rank six

Suppose exactly one actual nonflat neighbour triangle has
three nonflat sides. If its periods span a plane, the actual
triangle cocycles give one common potential on the union of
the three original open side localizations. Their three closed
differences have a sum of zero and share an auxiliary coherent
cone. The six effective slots have class rank at most two,
lift rank at most five and pure-area rank at least three.

If two triangle differences have independent classes, extend
them to a lift basis by three ordinary slots. The two-apex
bound applied with the auxiliary cone forces the ordinary
slots to form a matching. This matching covers at least two
vertices of the actual triangle. Two actual cones at those
vertices then carry four independent lifts of class rank two,
which violates the same bound.

Thus the triangle contributes one corrected lift line, with
at least two physical hosts. The class rank is two and the
lift rank is five. Counting the ordinary incidences and the
full-rank hosts leaves exactly two placements. The selected
graph, with the virtual slot drawn between its two actual
hosts, is a triangle and two isolated edges. The virtual slot
is either a triangle edge or an isolated edge. Its third
cyclic difference has zero corrected lift. All five grouped
periods span the detecting triple plane, including the
period of the side between the two nonzero hosts. The other
two side periods have nonzero transverse components. Further
constraints are needed on the two coherent representations
of the virtual lift.

If the three side periods lie on a line, restrict the signed
cap to its annihilator. The ordinary slots have class rank
one and exactly three independent lifts, on disjoint edges.
Their corrected areas have affine rank two. The existing
three-ordinary-component carrier argument gives an actual
four-face torus comparison at rank six. The two anchors and
the exceptional third ordinary chart veto the unique exterior
coface over a transverse end at six physical neighbour labels.
The signed boundary kills the seventh coefficient. Project
the resulting closed reverse link modulo the triangle period
line. It violates the unique projected ordinary relation.
This excludes the collinear full-side case at boundary rank six.

[Proof, independent review and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7508108682)

### Bare support and the rank-seven collinear exclusion

In the planar rank-six normal form, the two side periods
transverse to the detecting triple plane give a scalar radical
supported on the third vertex of the actual triangle. At a
bare exterior edge the signed reverse link is a circulation.
Each directed simple constituent has zero full period. Its
two transverse steps, if present, form a consecutive detour
which can be replaced by the grouped virtual edge. The
resulting five coordinates lie in the two-dimensional class
row space. A nonzero row uses at least two edges of the
selected graph triangle and therefore visits its three labels.

If both isolated slots occur in the total effective reverse
link, choose a constituent for each isolated slot. The union
covers all seven neighbour labels. Their endpoint potentials
agree in the radical direction off the transverse triangle
vertex, because the two circuits share the selected triangle.
The radical then becomes exact on the nine-label restriction
consisting of the mark, the other six neighbours and the two
exterior endpoints. This contradicts detection on every
nine-label restriction. Thus the two isolated class coordinates
cannot both be nonzero on any bare exterior edge.

For collinear full-side periods, the restricted cap still
gives three independent ordinary lifts of class rank one at
rank seven. The existing three-component carrier proof applies
with the actual ordinary mate translations and the unique
projected relation. In its last five-face residue the signed
reverse routes through the spare neighbour give equal
adjusted offsets at both ends of the transverse path. This
contradicts the middle-edge discrepancy. The three discarded
triangle sides contribute only in the period line, so the
prefix calculation retains its full original signed equations.
The collinear full-side case requires exterior boundary rank
at least eight.

[Proof, independent review and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7508338527)

### The planar full-side case requires three nonbare period directions

In the planar rank-six five-slot form, a simple bare reverse
circuit using one isolated slot uses exactly two consecutive
triangle edges and omits the other isolated slot. The omitted
triangle class is proportional to that other isolated class.
If both isolated slots have nonempty bare support, orient the
triangle cyclically and choose the isolated orientations so the
five grouped periods are
\[
(q_1,q_2,q_3,q_1+q_2,q_2+q_3),
\]
with the three triangle periods independent. The two isolated
bare supports cannot even share an exterior vertex. An actual
endpoint potential at such a vertex would integrate the whole
triangle circuit. In either virtual placement, each productive
bare row has a fixed actual relative potential between its
participating triangle and isolated hosts.

Let $N$ be the detector period image of the cycles supported on
the union of the actual exterior triangle edges, and let $W$ be
the three-plane supporting the detecting trivector. Gauge the
exterior increments into $N$ on the nonbare edges. For a coherent
potential $F=m+n$ with $n$ in $N$ and $m$ in a fixed complement,
its edge area modulo $\bigwedge^2 N$ on each nonbare edge is the
endpoint difference of $m\wedge n$. The corrected area of a
closed chart in this quotient is therefore a function of its
bare coefficients and endpoint potentials. The fixed actual
relative potentials on each isolated bare type make this area
factor through the two-dimensional chart class space. When
both isolated bare supports are empty, the remaining nonzero
bare triangle chains are proportional and can be compared at
their common physical host. Exterior fillings vanish in the
same quotient. The pure area fibre $\bigwedge^2 W$ thus lies in
$\bigwedge^2 N$, forcing $W\subseteq N$.

Among the 366 rational exterior boundary-rank-six closure orbits,
38, 111 and 130 have nonbare homology dimension zero, one and
two, respectively. These 279 orbits are excluded in either
virtual placement. On the 70 of the remaining 87 orbits with
nonbare homology dimension three, the detector is injective on
that subspace with image $W$. Both isolated slots must have
nonempty bare support and hence the five-period form above.
This reduction uses only the actual face boundaries.

[Proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7509598450)

### Nonbare homology dimension three is excluded

With all three selected triangle slots ordinary, their physical
mate potentials glue after quotienting by the cyclic sum of
those three periods. The signed cap and the one-apex area
comparison then force the three nonzero coefficients of the
triangle class relation to sum to zero. A productive isolated
bare row uses exactly two cyclic triangle steps. Its class
functional makes the corresponding two coefficients sum to
zero, a contradiction. Hence both isolated classes are bare-free
in the isolated-virtual placement. If the nonbare homology
dimension is three, its detector map is injective, so both
nonzero isolated classes require bare support.

For the virtual-triangle placement with two productive isolated
types, the triangle class-relation area remains nonzero modulo
the cyclic period sum. One virtual representative is coherent
at each of the two physical endpoints. Gluing each representative
separately with the two ordinary triangle charts requires an
unused exterior vertex at which only the opposite ordinary
chart meets that representative with inconsistent potential.
The two required vertices are distinct. Thus the two productive
vertex sets together have at most five vertices, forcing one
productive isolated bare support to have a single edge.

When the nonbare detector map is injective, a coherent chart
with one bare edge has homology image rank one. Its parallel
outer triangle chart has the same class and bare coefficient.
The selected independent lifts would give two simple circuits
with equal full exterior class and unequal corrected area.
The exact census checks 25,269 circuit occurrences in 3,762
class families across the 70 closures. Only 175 circuit pairs
have nonzero corrected area difference after killing their
common class. Every such circuit uses at least five vertices.
With an ordinary outer chart, its entire star avoids the
opposite productive bare vertices. For a virtual outer chart,
the actual transverse side calibrations give either the same
avoidance or a closed representative subchain on one scalar
level with unchanged corrected lift. The five-vertex bound
forces omitted opposite stars of that subchain to vanish by
its signed boundary equation. Exactly one of the 175 circuit
pairs passes endpoint avoidance. Its only possible opposite
bare edge meets an isolated nonbare vertex and cannot be the
bare support of a closed chain.

This excludes singleton isolated bare support in both virtual
placements, and consequently all 70 dimension-three closures.
The planar rank-six case retains the 17 exterior closure orbits
with nonbare homology dimension four, five or six.

[Proof, independent reviews and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7510372444)

### The isolated-virtual placement is excluded at boundary rank six

When all three selected triangle edges are ordinary, the
three coefficients of their class relation are nonzero and
sum to zero. The sum of their cyclic periods is nonzero by
the single-cone comparison. A nonzero bare reverse constituent
with no isolated slots uses exactly two or all three triangle
steps. Two cyclic steps force the sum of the two corresponding
class coefficients to be zero. Three steps force the cyclic
period sum to be zero. Together with the productive isolated
row exclusion, this makes every selected chart bare-free.

For bare-free charts, their simple constituent classes span
a subspace of the nonbare detector kernel. At nonbare homology
dimension four this kernel has dimension at most one, below
the selected class rank. At dimensions five and six the exact
circuit-span area test excludes all relevant two- and
three-dimensional subspaces. It checks 298 and 1,076 planes
and 7,990 three-spaces. The corrected pure-area fibre has
rank at most two throughout. Thus the isolated-virtual
placement is excluded on every exterior closure orbit.

### Nonbare dimension four with injective detector is excluded

If the nonbare homology has dimension four and its detector
image is four-dimensional, the map is injective. Both
productive isolated types occur, and the two actual virtual
triangle representatives require two unused exterior vertices.
A singleton bare support is therefore mandatory. The two
actual virtual representatives cannot both meet an endpoint
of an opposite productive bare edge. The direct virtual side
is vetoed on its entire star, and simultaneous incidence of
both original transverse sides would integrate the omitted
virtual period. The exact singleton circuit comparison retains
each physical representative separately, with unequal area
relative to the isolated lift and disjoint opposite-endpoint
intersections. All fifteen closures give zero candidates.

The remaining dimension-four cases have a one-dimensional
nonbare detector kernel and three-dimensional nonbare period
image. Their 253 circuit-generated nonbare kernel lines give
four with nonzero normalized area variation, constraining the
cases with no productive isolated types.

[Proof, independent reviews and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7510736213)

### Complete exclusion at exterior boundary rank six

For nonbare homology dimension four with three-dimensional
period image $N=W$, the nonbare detector kernel is a line.
On eleven of the fifteen closures, the normalized corrected
area on every circuit-generated kernel line is constant.
In the two-productive case, each singleton carrier has class
image of rank one or two. Rank two supplies a nonbare simple
kernel generator in that very carrier. The adjusted area and
full graph-cycle image tests handle all 184 lines of those
eleven closures, including the common-class branch with two
rank-one carriers.

The other four closures have at most four normalized actual
nonbare lift types on their exceptional line. Their circuits
all contain a common six-vertex set. The omitted-step star
constraint therefore excludes one productive isolated type
and a two-step Q-only row. In the three-step zero-type case,
the two isolated charts and the three actual common-host Q
chart differences give five distinct normalized lifts on
that line. Independence of the five selected lifts forces
these distinctions. The bound of four gives a contradiction.
The star-shaped bare graph cannot support two productive
isolated types. On the remaining three masks, the exact
carrier-dependent section test and a scalar potential
constraint on the component of the singleton bare edge
exclude every two-productive configuration.

On the sole dimension-five closure, 13 of the 298
circuit-generated nonbare kernel planes have positive
corrected pure-area variation. None of their 2,329 independent
circuit pairs has full graph-cycle image in the plane.
Thus two actual bare-free coherent charts with proportional
nonzero classes have proportional corrected lifts. This
excludes zero and one productive type. For two productive
types the singleton carrier test uses the actual two
nonbare cycle images and their separate sections on the
combined kernel span of dimension at most two. All 298
plane cases and the lower-dimensional span cases are excluded.

On the sole dimension-six closure, the bare graph is a
triangle, allowing at most one productive isolated type.
The same proportional-class lemma follows from full graph
cycle-image containment and equality of the actual line
and plane sections on shared classes. The exact check has
5,360 independent circuit pairs on 50 positive planes, and
1,050 positive three-spaces, of which 300 survive the
coherent pair test. All 6,060 shared-class template
comparisons agree and no independent coherent triple occurs.
The two possible productive-type counts both contradict the
proportional-class lemma.

The unique three-sided nonflat neighbour triangle with
planar exterior periods is therefore impossible at exterior
boundary rank six on all 366 rational closure orbits.

[Dimension-four line proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511556309)
[Exceptional lift types](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511557107)
[Final dimension-four exclusion and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511557785)
[Dimension-five proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511558447)
[Dimension-six proof, review and complete exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511558964)

### Two-apex toral area through eight exterior faces

For a simplicial two-complex on at most nine vertices with
two nonadjacent apices and at most eight faces avoiding both,
the rational toral second homology image has dimension at
most one. In a face-minimal rank-two carrier all nine labels
occur and every edge has face degree at least two. A nonzero
seven-vertex toral restriction would be the Csaszar torus,
using one apex and all eight exterior faces. The remaining
exterior vertex then has link $K_{2,k}$, and inverse stellar
subdivision of the missing apex edge contradicts the
eight-vertex toral image bound.

With seven-vertex restrictions zero, the avoidable vertices
form an independent set of size $k$. The graph edge bound,
Euler inequality and link homology restrictions imply
$\binom{k}{2}+2\delta+\epsilon\le k$, where $\delta$ counts
extra vertices from splitting the links and $\epsilon=1$
unless both apices are avoidable. Thus $\delta=0$ and at most
two exterior vertices are avoidable. The sum of the apex
link degrees forces at least nine exterior faces, a contradiction.

For at most seven exterior faces the minimal one-area carrier
period bound gives a decomposable image. Together with absolute
one-apex vanishing, this transfers the five-slot normal form
and the inclusion $W\subseteq N$ to boundary rank seven. The
independently replayed catalogue of 982 rational closure orbits
has 602 with nonbare homology dimension at most two, all excluded.
At rank eight one-apex vanishing fails on the seven-vertex
Csaszar torus with one apex. The two-apex image bound survives,
and the class-to-lift comparison requires a separate argument.

[Proofs, independent review and closure replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7511729309)

### Rank-seven injective nonbare case

If the detector is injective on nonbare homology, both isolated
bare types occur. Their occupied exterior vertices leave at
least two unused labels, so one type has a singleton bare edge.
The corresponding actual ordinary or virtual outer triangle chart
has the same normalized full class as that isolated chart and
has a distinct corrected lift. Both actual carriers have cycle-image
rank one, by injectivity on nonbare homology. The same-class simple
circuit area and endpoint comparison leaves 41 of 264 dimension-three
closures and one of the 99 injective dimension-four cases.

When both supports are singletons, the two chart pair differences
must remain independent after quotienting by their full class plane.
The whole actual virtual union graph must have cycle image in its
common class line. The resulting two-singleton comparison has 48
remaining circuit assignments, with two exterior closure masks.
In each assignment the entire span of the eligible middle chart
simple circuit lifts, together with the four outer lifts, has rank
four. The middle triangle slot requires a fifth independent lift.
The sole remaining dimension-three closure has bare singleton
$(3,5)$ and opposite bare support $\{(0,6),(1,6)\}$. All 99
injective dimension-four closures and 263 of 264 dimension-three
closures have therefore been excluded. A separate full-edge/path-tree
rational replay checks every original circuit comparison and all
48 middle rank certificates.

[Proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512051101)
[Companion replay inputs](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512051758)

### The rank-eight single-apex exception

Suppose every bare exterior edge meets a single vertex $c$.
Gauge every nonbare period into its cycle period image $N$.
Choose a complement $V=M\oplus N$ and write $F=m+n$ for
a coherent chart potential. Put $d(F)=m\wedge n$ modulo
$\bigwedge^2N$. On nonbare edges the area term telescopes
as the endpoint difference of $d(F)$. On a closed chart,
translate the entire potential to $F(c)=0$. The resulting
doubled area modulo $\bigwedge^2N$ is
$-\sum_x C(cx)d(p_{cx})$, a fixed linear functional of the
signed bare coefficients. Actual exterior fillings vanish
in this quotient, and the bare coefficients descend to the
full exterior class. Thus every class relation has area in
$\bigwedge^2N$. The original signed cap already supplies
$\bigwedge^2W$, forcing $W\subseteq N$ without requiring
absolute one-apex vanishing.

A nonzero single-apex class-zero area at boundary rank eight
forces the eight exterior faces of the seven-vertex Csaszar
torus. This gives one rational closure orbit, with nonbare
graph $K_6$ and one isolated vertex. Its nonbare homology
dimension is two and its bare graph is a star, so the preceding
argument excludes it. Every other rank-eight closure has
absolute one-apex vanishing. The two-apex image-dimension
bound then gives the basic planar five-slot normal form and
$W\subseteq N$. The two nonzero virtual corrected lifts are
equal and the third has zero corrected lift and full class.
Its raw chain remains an actual exterior boundary.

There are 2,116 rational rank-eight closure orbits, with
1,037 of nonbare dimension at most two. All 1,037 are
excluded, including the exceptional star. An independent
full-edge rational replay confirms the marked torus and the
complete closure catalogue.

[Star proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512343824)

### Completion of the rank-seven dimension-three branch

The remaining closure with bare supports $\{35\}$ and
$\{06,16\}$ admits a joint actual coherent cycle-image
space $S$ of dimension two or three, disjoint from nonbare
homology. It is generated by simple circuit classes and
contains the singleton class. The exact 51 planes and 634
three-spaces reduce to six three-spaces by the necessary
pure-area fibre rank test.

Every coherent opposite productive support is contained in
a potential-closed graph obtained from a spanning tree of
the nonbare-plus-opposite-edge graph. The ordinary outer
chart must avoid both singleton endpoints. Its class image
cannot carry both opposite bare coefficients. When the
outer chart is virtual, its two physical representatives
have their common auxiliary potential and equal full class,
and each singleton endpoint occurs in at most one of the
representatives. Among 90,368 tested level/endpoint assignments,
all 280 nonzero intersections are lines missing bare edge
06. The independent audit also verifies the endpoint veto
without the shared-host level restriction. The required
opposite full class never occurs. This excludes the final
mask and completes all 264 dimension-three closures.

[Final proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512471166)

### Complete rank-eight injective nonbare branch

For two singleton productive supports the three remaining
closure masks have 277 candidate rows from the middle lift
rank test. The physical middle chart must supply a simple
constituent outside the four outer lift span. Its union with
the outer constituent at each actual shared host must be
coherent. For a virtual middle chart the two physical
representatives must each supply such a constituent, and
their common auxiliary union is coherent. All 277 rows fail
the full union-cycle image tests.

The remaining 20 opposite multi-edge rows generate 1,295
planes and 20,517 three-spaces of joint coherent cycle
images $S$. The necessary area fibre and support tests retain
59 rows, all of dimension three. The rank-four detector
then identifies $H/S$ with the actual detector space. Each
actual coherent opposite support lies in a potential-closed
spanning graph. For a virtual opposite outer chart, intersect
the full corrected-lift spaces of its two physical reps with
their actual omitted star and shared-host constraints. The
resulting lift space must differ from that of the opposite
isolated chart on their common full class carrying every
opposite bare edge. The exact full-graph test leaves one
mask with singleton $\{45\}$ and opposite $\{26,36\}$.
Its opposite coherent full-support lifts lie on two lines
with the same class image. Every one of the 84 possible
four-outer lift sets has rank three. This contradicts the
required five independent lifts.

All 696 rank-eight dimension-three masks and all 312
injective dimension-four subcases are excluded. An independent
spoke-gauge, direct-edge, Pruefer-tree replay confirms the
entire finite comparison and all final rank-three certificates.

[Complete proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512795000)

### Complete rank-seven dimension-four branch

For the noninjective case $N=W$, the nonbare detector
kernel is a line. The exact 1,951 circuit-generated lines
on the 99 closures contain 55 exceptional lines of positive
normalized area variation. Each has at most four nonbare
lift types. As at rank six, zero productive types would
force too many types or an impossible omitted star. For
one productive type the eight possible outside bare edges
give 146 candidate lift spans, all of rank at most four.
For two productive types, compare actual coherent singleton
carriers of rank one or two at equal full class. On constant
lift lines adjust by the common kernel lift. On exceptional
lines retain the separate actual carrier lift maps. The
remaining directed support comparisons on the 54 constant-line
masks and 45 exceptional masks cannot satisfy the corresponding
comparison on the other productive support. A separate exact
Fraction and root-six replay confirms all line partitions,
rank profiles, span obstructions and witness counts.

Together with the injective case, all 99 rank-seven
nonbare-dimension-four closures are excluded.

[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7512928060)

### Rank-eight dimension four with zero or one productive type

For $N=W$ the nonbare detector kernel is a line. In the
one-productive and the zero-productive two-step cases, the
two used triangle charts have proportional bare coefficients
and independent classes. Their normalized difference at the
actual shared host gives a third independent nonbare lift on
the kernel line. The omitted chart and inactive isolated
chart supply the other two. The signed whole-star constraint
forces all productive endpoints outside the common vertices
of the omitted nonbare circuit type family.

The exact 7,296-line census on 312 closures leaves only
three four-type masks with any outside bare edge. Each
has one available bare edge, and 80 joint class planes
pass the necessary area test. An ordinary used chart
must have rank-one cycle image, since an internal kernel
line would identify the omitted lift and the distinct
shared-host difference. At least one physical representative
of a virtual used chart must likewise have rank one.
All 47 remaining virtual-used assignments fail the actual
whole-graph generator test for the rank-two representative.
An independent root-six replay confirms every partition,
quotient rank, physical host and generator comparison.
Thus zero and one productive isolated types are excluded
on every noninjective dimension-four rank-eight closure.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7513181894)

### Two-apex toral area with nine exterior faces

With nine exterior faces, a minimal rank-two carrier whose
seven-vertex restrictions have zero toral area attains equality
in the earlier incidence bounds. Two exterior vertices are
avoidable. The graph has 34 edges, missing precisely the apex
pair and the avoidable pair, and there are 25 faces. The two
avoidable links are seven-cycles. There are three exterior
faces at each avoidable label, three on the other five labels,
and four further faces at each apex. The exact two-cycle-link
and face-incidence enumeration gives 583,391 degree-valid
complexes. Of the 6,273 with second Betti number two, 5,253
have rational toral cup image rank zero and 1,020 rank one.

If a seven-vertex Csaszar torus occurs, at most one further
exterior triangle involves the unused exterior label $c$.
The second-apex link on the six torus exterior labels is a
forest. Each nontrivial tree must contain a vertex joined by
both apex triangles through $c$. Otherwise its two leaves
are the endpoints of the extra exterior triangle, and the
path cone gives a forbidden null-image sphere. In the relative
chain complex modulo the torus, all edge generators are then
linear combinations of the two edges from $c$ to the apices,
whose relative boundaries are independent. Hence relative
first homology vanishes and the complex has first Betti number
at most two. Its toral area image has dimension at most one.

Both arguments prove the two-apex image-dimension bound for
nine exterior faces. An independent full-edge rational replay
confirms the entire equality census and forest Betti tests.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7513478715)


### Higher-dimensional rank-seven closures

The dimension-six closure with mask $34871428$ and the dimension-eight
Fano closure with mask $412107265$ are excluded in both virtual
placements under the same actual five-slot hypotheses. The exact screen
uses the entire cycle images of coherent host graphs and the common
actual-face filling. An independent replay reconstructs all $1172$
unoriented simple circuits and obtains graph cycle images from
vertex-edge incidence nullspaces before integrating areas in the final
quotient. For the other dimension-six mask $39069824$, the all-bare-free,
isolated-virtual and exactly-one-productive cases are excluded. This
leaves its mixed virtual-on-$Q$ configurations with zero or two productive
types. Together with the low-dimensional result, $967$ of the $982$
rank-seven closure orbits are excluded.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7513930035)

### One-apex defects at exterior boundary rank nine

In a one-apex comparison with exterior boundary rank nine, choose a
face-minimal carrier of nonzero toral area image. Its second Betti number
is one and its first Betti number $t$ is at least two. If $n$ is the
number of vertices and $r$ the number of exterior faces, total and
exterior edge-face incidences give $n+2t\le r+3\le12$. Thus $t=2$ and
the carrier has seven or eight vertices. In the seven-vertex case the
carrier is a Császár torus. Its punctured complement has injective
period map on first homology, so a ninth independent actual exterior
triangle must meet the seventh exterior label. In the eight-vertex case
equality forces $24$ edges, $16$ faces, a universal apex and every edge
incident with exactly two faces. Splitting disconnected vertex links
preserves the nonzero toral image and gives a connected orientable
surface. Its Euler characteristic forces genus one and no splitting.
The exterior faces therefore form a punctured eight-vertex torus.

The exhaustive rational closure catalogue comprises $3467$ orbits with
nonbare dimensions zero through six occurring respectively $32$, $352$,
$1066$, $1243$, $641$, $115$ and $18$ times. Six punctured eight-vertex
torus closure orbits and three Császár-extra orbits overlap in one orbit.
Three of the eight possible defect orbits have a star of bare edges and
are excluded directly by the signed cap. On the nondefective closures
the rank-nine two-apex bound gives the five-slot normal form and
$W\subseteq N$ with the actual coherent host and filling hypotheses.
Hence $1445$ of the $1450$ closures of nonbare dimension at most two
are excluded. The five possible nonstar defect masks still to be treated
are $1903496$, $34473170$, $34824834$, $75613776$ and $346036261$.
The one-apex classification and this conditional exclusion count were
verified independently by exact full-edge rational replay.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7513930951)

## Alignment of a shared triangle period

If the nonflat sides of all actual neighbour triangles consist of
three edges with periods on a common line, that line lies in the
support of the detecting triple. This includes the path and star
formed by two two-side triangles sharing a nonflat edge. Restricting
the front cap to directions that annihilate the line leaves four
ordinary closed exterior links. Their proportional homology and
coherent carrier comparison force this restriction to have rank two.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7467496964)

## Two actual two-side triangles with a common nonflat edge

At seven nonflat neighbour edges, suppose there are exactly two
actual nonflat neighbour triangles and each has two nonflat sides.
If they share a nonflat edge, their three nonflat sides form a path.
For the excluded star, the signed sum of the original spoke links
closes at the centre. The existing four-component and reverse
six-cycle arguments apply to this closed sum. In the remaining
two-matching placement, the spanning punctures and the universal
puncture with one extra exterior boundary are excluded by the
original signed coefficient equations. The latter computation
forces zero in all 60,203 assignments over 77 exterior period maps.

[Three-spoke exclusion and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7468070059)

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7467946206)

If one of the two actual nonflat triangles has all three sides
nonflat, its periods span a plane. A rank-one triangle would give
three independent scalar directions supported on actual stars,
contrary to the common coherent defect-line bound.

[Period-plane proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7467837334)

## Two actual triangles with disjoint nonflat sides

If each of the two actual nonflat neighbour triangles has two
nonflat sides and the pairs are disjoint, at least one of the two
closed two-spoke links represents a nonzero exterior homology class.
When both links bound, any participating transverse bare edge of
the defect carrier requires a reverse six-cycle through all three
ordinary matches. The compulsory matching incidence excludes the
two-spoke detour and transfers the genuine leaf anchor.

With one active two-spoke chart, two active matches and an ordinary
bounding defect, the universal nine-face puncture cannot span the
exterior boundary space. Coherent path transport excludes all 588
paired tuples. With a further planar bare edge, the signed boundary
equations force the target coefficient to zero in all 350 placements.

[Proofs and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7468269658)

In the four-component placement, a participating bare reverse link
forces the nonzero effective period relation coefficients to have
equal absolute value. When both centres are active and the ordinary
coloop is inactive, the spare label can contribute a signed triangular
circuit to the reverse link. An actual signed three-cycle realizes
this configuration with rank-four exterior periods and vanishing cone
areas. The rank-three cap condition remains to be used in this case.

[Reverse-link classification and integer replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7468421634)

When the active components are one specified centre and three
ordinary matches, the inactive two-spoke chart contributes only
along the independent coloop period. Projection leaves the same
original signed rank-nine and rank-ten systems on the active
charts. Their exact exclusions bound the exterior boundary rank
by eight in this placement.

[Signed high-rank transfer](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7468504700)

### Exclusion at every boundary rank with an inactive two-spoke chart

When one specified centre and three disjoint ordinary matches are
active, their available apices partition the seven neighbours. The
two outward coefficients of the inactive chart contribute their
signed sum in the independent period direction. The reverse-link
and mixed-face equations keep the original cofaces, including
all-exterior tetrahedra, with the same singleton and mate groups
as signed Case 2C.

At a used bare exterior edge, a simple reverse-link constituent
through a matching edge uses all three matches and exactly one
active spoke. Its inactive spokes could only occur as a cancelling
pair. Their common centre already has a mandatory nonflat edge,
so a simple circuit cannot use both. The seven-cycle supplies the
full potentials at both endpoints. Their four levels have sizes
one, two, two and two. The selected leaf is at the singleton
level, and both inactive spokes have period outside the active
three-plane. The entire compatible neighbour graph is the
seven-cycle, so each endpoint has no coface with three neighbours.

These full-potential identities transfer the signed Case 2C
exclusions through rank eight. Together with the rank-nine and
rank-ten exclusions, they rule out this placement. The local
integer replay checks 420 incidence tables and confirms the
compatible graph for all 3,024 productive seven-circuits.

[Proof, independent review and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7486843562)

### Exterior boundary rank at most nine with two active centres

Suppose both specified centres and two ordinary matching charts are
active, and the remaining ordinary edge has an independent period.
The rank-ten signed sieve uses the six active supplier labels and the
seventh spare. When all four groups veto a possible exterior face, the
face boundary kills the remaining spare coefficient. The exact test
leaves six quartets from 36,545 area quartets over 4,022 exterior
triangle closures.

The complementary thirteen-label triple-product bound makes the
four-dimensional detecting space inject on every nine-label induced
restriction. In five quartets, every allocation has a matching chart
containing six exterior labels with constant transverse spoke values.
These labels, the two mates and the mark give an exact transverse
direction on nine vertices. The same cut handles five allocations
of the last quartet. In its remaining allocation, an occupied bare
edge gives one transverse spoke value for all six active physical
labels. The two mates, a suitable centre and the mark now give the
same obstruction with five exterior labels. This excludes rank ten
in this placement.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7481493274)

### Exterior boundary rank at most eight with two active centres

A free exterior edge with its triangle or a zero-period triangle
with class independent of the common chart line raises boundary
rank nine to ten. The original detecting classes extend, and
naturality preserves their injectivity on nine-vertex restrictions.
Exterior two-cycle vanishing survives and the one-cone comparison
applies to the enlarged exterior.

The exact signed exclusion covers 228,225 period lines in the
single-circuit-line case and 62,407 circuit-generated planes in
the finite case. The original four-chart equations allow the spare
supplier except where every active group vetoes every closure face
of a tested edge. No line or plane survives. The two-active-centre,
two-matching placement therefore has exterior boundary rank at most
eight.

[Proof, replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7482201543)

### Exclusion at every boundary rank with two active centres

The signed lower-rank transfer excludes ranks through six.
At the critical rank-six edge the active groups veto its unique
exterior face, whose boundary forces the physical spare coefficient
to vanish. The rank-eight computation excludes all saturated
coherent support spans over the exact rational signed equations.

At rank seven the saturated support images must span the full
four-dimensional period kernel. Four five-face carrier overlays
remain. The actual second-anchor potentials exclude the overlay
with added faces 036 and 236. On the other three overlays the two
anchor rims force the common exterior homology class onto the rim
line. The exact terminal area test has zero survivors among
3,064 kernels. Together with the rank-nine and rank-ten results
this excludes the entire two-active-centre placement with two
active matches and one independent inactive ordinary period.

[Lower ranks](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7483717891)
· [Rank eight](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7483801810)
· [Final proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7485147996)

### Five active charts with one singleton and three mate pairs

When all five charts are active, four apex components can have
one singleton and three mate pairs in two ways. The two specified
centres can coincide, or one specified centre can belong to an
ordinary match. Both placements are excluded at every exterior
boundary rank.

The two charts in the shared component agree in corrected area.
Use the sum of their periods in the cap and keep one original
representative. The difference of the original coefficients
multiplies an independent period in the reverse-link equation.
For the merged matching component, the physical mate translation
projects to the grouped direction in the signed moment equations.
The full translation still controls actual compatibility.

A used bare edge gives a unique compatible seven-cycle with five
potential levels. The selected steps of the two overlapping charts
are consecutive at the shared neighbour. At an incident exterior
edge, their normalized coefficient difference equals the signed
mixed boundary at that vertex. This identity and the full spoke
potentials give the endpoint equations needed for the rank-eight
carrier proof. The projected signed moments also retain the
rank-nine and rank-ten exclusions. The exact local replay checks
120 incidence tables and 616 productive seven-circuits.

[Proof, independent review and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7488660812)

### Ordinary path in the five-active placement

With two singletons, one mate pair and a three-neighbour path,
the two path chains use one actual potential at their shared
neighbour. Their corrected areas agree. The grouped cap keeps
the sum of the two path periods, while the reverse link retains
their coefficient difference along the independent period.

At exterior boundary rank six choose both anchors outside the
path. Each original path chain has the exceptional nonplanar
area and supplies its own actual translation to its outer mate.
Both translations exclude the mixed cofaces across the unique
test face. The original reverse link then gives a contradiction
using the full signed period relation. The same four representative
areas give the lower-rank exclusions.

At rank ten the five original fillings give 903,051 exact
rational systems across 4,022 exterior closure orbits. All are
inconsistent. The sieve assigns a mixed face to the path direction
when a single exterior witness supplies all required matching
translations. At rank nine, if the zero-period simple
circuits generate one homology line, passing to its quotient
already fixes every relevant coherence veto. The 149,352 exact
systems for this branch are inconsistent as well.

[Proof, independent audit and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7489960292)

For rank-nine circuit planes, each chart's vetoed edges can
determine coefficients on other edges. If the filling row of
an edge is in the span of a chart's veto rows, subtract the
same combination of those edge evaluations from that edge
evaluation. The resulting functional annihilates exterior
boundaries and gives the chart's coefficient as a function
of the common homology class. A signed equality between two
determined coefficients therefore gives a homology equation.
Across eleven exterior triangle closures, one such equation
per closure excludes 755 residual planes and all 239,322
corresponding signed assignments.

[Proof, scope of the scalar test and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7494198180)

Exterior boundary rank nine is excluded for the ordinary path.
A missing exterior edge can be completed with a free triangle.
A zero-period triangle whose class is independent of the common
chart class can also be attached. Each operation raises the
boundary rank to ten and preserves the signed chart data.
On the complete exterior graph, the area screen retains 62,407
circuit-generated planes over 3,467 exterior triangle closures.
Relaxing the coupling between nonparallel filling rows leaves
1,267 planes. Complete elimination with the five original filling
blocks gives zero witnesses in 1,517,034 exact signed systems on
those planes. The separate one-line exclusion covers the rest.

[Rank-nine proof, independent review and complete replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7494763068)

Exterior boundary rank seven is also excluded. Choose both
comparison anchors outside the path. In a five-face carrier,
the first anchor vetoes both transverse ends. If the path is
the only possible mixed supplier, the two original path supports
have a common matched vertex on at least one terminal face.
The zero-total moment at that face projects to the path direction.

In a four-face carrier with a four-label transverse basis, both
original path charts use the same disjoint pair of transverse
edges. Their shared potential would connect the components if
the pairs differed. For a five-label strip, a common witness on
each tested face suffices. In the final two-outer-end geometry,
subtracting the original reverse-link equations cancels their
common terminal moment and exposes the nonzero middle filling
coefficient. The six- and seven-face comparisons transfer with
the same outside anchors.

[Rank-seven proof and audit](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7491205483)

At exterior rank eight with a complete exterior graph, the
zero-period simple circuits must span the full three-dimensional
period kernel. If they span only the common chart line, the quotient
by that line already determines all simple-circuit coherence
and chord vetoes. The true period map factors through a further
two-dimensional quotient. Equality of the two projected path
areas requires their prequotient difference to have skew rank
at most four. These conditions, with the original five filling
variables, yield 14,535 inconsistent rational systems over
2,116 exterior closure orbits.

[Rank-eight one-line proof, independent audit and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7491482053)

If the zero-period simple circuits span a plane, quotient first by
that plane. The true periods are a further line quotient. This
preserves the coherence and chord vetoes of the five original
supports and of the central path union. The four grouped corrected
areas must have three independent differences supported on a
three-plane after the final quotient. The two path areas agree
there. Exact area screening leaves 38,365 of 21,783,247 circuit
planes across 2,116 exterior closure orbits. The signed filling
and line-quotient tests find zero witnesses in 2,409,804 systems.

[Rank-eight plane proof, independent review and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7492743056)

With three-dimensional saturated span, the sum of the five
chart support images and the central union is the full period
kernel. Two distinct two-planes generated by coherent circuit
pairs are necessary. If one support image is three-dimensional,
two such planes come from a circuit basis of that support.
The geometric and area tests leave 183,437 kernels. The exact
signed replay checks the original five separate fillings and
the central potential. It excludes 50,948 kernels outright and
132,489 on their triangle line. Any class off that line transfers
to the full rank-nine exclusion. The replay has zero witnesses
or unresolved conics.

A missing exterior edge can be added with a free triangle,
transferring to rank nine or ten. The line, plane and full kernel
exclusions therefore cover all exteriors at rank eight.
Together with the previous ranks, this excludes the five-active
ordinary-path placement.

[Complete rank-eight proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7496280318)

## Two transverse bare edges in the three-edge path

Suppose the two actual two-side triangles share a nonflat edge
and their three nonflat sides form a path. If precisely two of
the ordinary charts are active, a universal-rim nine-face torus
puncture spanning the exterior boundary space cannot have exactly
two transverse participating bare edges. The reverse circuits
force a defect mate at a path terminal. The leg reaching that
terminal has zero period in the carrier gauge, so a lift of the
split path needs at most one zero-transport jump. The exact
signed tests include an additional participating planar bare
edge of zero or nonzero period and exclude 47,138 placements.

[Proof and portable rational replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7468915707)

## Spanning nine-face puncture in the shared-side path

With exactly two active ordinary matching charts, a universal-rim
nine-face torus puncture cannot span the exterior boundary space in
the shared-side path placement. The mixed area of the ordinary charts
requires at least two transverse participating bare edges. The prior
paired exclusion covers two transverse edges with at most one further
participating planar edge.

When exactly three participating bare edges are transverse, the
signed demands at two transverse levels leave 68 transport cases.
After propagation of the necessary coface incidences, the remaining
366 assignments each give a two-equation contradiction in the shared
spoke potentials. The four-edge case fails the signed forest test,
including the placement in which a participating edge has zero full
period and its coefficient splits between the two path legs.

[Proofs, rational replay, and independently checked certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7469434665)

## One additional exterior boundary in the shared-side path

Suppose the universal-rim nine-face defect puncture and one
additional actual exterior triangle span the ten exterior boundary
rows. With exactly two active ordinary matching charts, the
two-reverse-order placement is impossible. The exact signed
coface test imposes a single vector potential at each unknown
spoke and all seven mandatory tetrahedra of the actual defect
rim. The independent replay excludes all 786 final placements.

If the added triangle has only one edge outside the puncture,
its period lies in the puncture plane. The corrected mixed area
then requires two reverse orders, excluding this extension.
For one reverse order with two or three outside edges, both
matching circuits use outside edges of the added triangle and
their common contact vertices there avoid the participating
nonzero-period genuine bare endpoints.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7469866979)

The single-reverse-order placement is also excluded. The 1,252
remaining circuit pairs across 52 period maps give 649,788
representative layouts under the matching and defect symmetries.
The signed tetrahedral boundary equations and a common vector
potential on the shared cofaces exclude every representative,
including all layouts with absolute reverse path coefficient two.
This closes the universal-rim added-row extension in the
shared-side path placement with two active ordinary matches.

[Single-order proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7470409089)

## The six-label rim in the shared-side path

For two active ordinary matches, a six-label-rim torus puncture
spanning ten exterior boundary rows is impossible. A participating
transverse bare edge lies inside the rim and supplies an actual
reverse constituent. The defect potentials at the exterior vertex
off the rim remain free. A closed defect localization has zero
cone area since its potential takes at most two values, so its
nonzero corrected defect is a linear condition on its actual
exterior filling. The exact computation excludes 524,190
representative layouts across 1,010 circuit pairs on twelve
puncture types.

This completes the classified minimum defect carrier exclusions
for the shared-side path with exactly two active ordinary matches.

[Six-rim proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7470709856)

## Three active ordinary charts on a planar full rim

In the shared-side path placement with three active ordinary
charts forming an incident pair and a separate edge, a full-rim
defect carrier with planar exterior boundary support is impossible.
The spanning nine-face puncture and the addition of a triangle
with one new exterior edge meet this hypothesis.

The signed reverse circulation at a nonplanar participating bare
edge forces all three active ordinary steps into a simple directed
circuit. They exhaust the five available neighbour labels. The
directed circuit fixes the full spoke offset between the two
ordinary components through actual neighbour edge periods.
The common signed bare weights cancel the mixed area by the
closed-chain period equation, contradicting the restricted rank two.

[Signed reverse and area proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7470804444)

## Three active ordinary charts on the remaining defect carriers

For an incident pair and a disjoint active ordinary edge, let
$D$ be the difference of their normalized corrected component
areas, $p$ the path period and $U$ the inactive defect plane.
Contraction on the annihilator of $p$ forces the disjoint edge
period into $U$ off the $p$-line. It also gives $p\wedge D=0$
and makes $D$ nonplanar.

For a six-label rim, a participating transverse bare edge lies
wholly on the rim and fixes the directed reverse pentagon.
A bare edge meeting the seventh exterior vertex can insert at
most one defect mate in one connector. Its detour has the same
full period as the direct connector by zero circulation. Thus
the relative spoke offsets agree across all participating bare
edges and their projected signed period sum cancels the mixed area.

For a universal rim with one added exterior boundary row,
the common reverse pentagon anchors all nonzero participating
bare edges. The actual signed filling of the added triangle
is retained in the circuit census. Exact rational elimination
excludes all 117,688 representative layouts across 1,252 circuit
pairs, including the layouts with zero reverse path coefficient.

[Six-label-rim proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471052082)
· [Full-rim proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471129601)

## Three active ordinary components require boundary rank at least eight

In the shared-side path with three active components, the
three component corrected areas are affinely independent.
Two-cone carriers at exterior boundary rank at most five
confine all such differences to an exterior-square line. At
rank six the only remaining carrier has four exterior faces
and two actual added triangles. Their transverse ends are
disjoint. One end lies entirely in the universal coverage of
the two anchors. The third component has a nonzero middle-edge
discrepancy, which forbids its one-neighbour cofaces there.
At most one other neighbour can contribute and the signed
boundary forces its coefficient zero. The closed reverse link
then violates the full-support ordinary relation modulo the
path period.

[Signed rank-six proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471465622)

At rank seven, the signed carrier transfer excludes minimum
comparisons with four, six or seven exterior faces. A five-face
comparison leaves the two disjoint transverse ends. Signed
closure forces the second anchor to have planar corrected
difference. In the three-disjoint-edge placement, the spare
neighbour must occur at both ends. The two actual reverse
routes give identical offsets from that neighbour to the
exceptional matching pair, contradicting the nonzero middle-edge
discrepancy. The incident-pair placement is also excluded by
the original reverse period relation. Thus both placements
require exterior boundary rank at least eight.

[Signed rank-seven proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471649619)

## Spanning carriers in the three-component shared-side path

For a planar spanning carrier with an anchor missing at most
two labels, a potentially nonzero mixed area leaves two disjoint
transverse stars. Their reverse orders coincide. In the
three-singleton placement the distinct spare detours change
the full spoke offset across the plane-valued bridge, excluding
the spare from the bridge cofaces. This applies to spanning
first-Betti-number-two carriers at ranks eight through ten.

For a carrier with unique exterior edge lifts, summing the
original neighbour reverse chains along a split vertex's chosen
copy gives a closed chain. The mixed terms cancel in pairs by
actual lifted exterior face incidence. A nonzero common split
boundary forces every active ordinary step in a simple reverse
constituent. Comparing its order and full periods with the
constituent at the other bridge endpoint excludes both regular
split placements. Thus regular spanning carriers are impossible
at ranks eight through ten.

When a single physical exterior edge requires two disjoint
copies, the secondary sheet gives opposite boundary terms
in the two signed sums. The full periods of the routes through
the spare on each side then give equal prefixes to the
exceptional mate. This excludes the remaining rank-eight
branched spanning carriers in both placements.

[Regular spanning exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471933261)
· [Complete spanning exclusion at rank eight](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7471988531)

## Seven-face minimum carriers at rank eight

With three active ordinary components, a minimum two-cone carrier
cannot have seven exterior faces at exterior boundary rank eight.
For one exterior split, pairing the signed reverse chain on the
transverse opposite edge of the added triangle with the reverse
chains on one sheet gives equal mixed boundary and ordinary edge
coefficients. In the surviving local configuration, a nonexceptional
chart must omit all three vertices of the added triangle.

A second minimum comparison on the original exterior rows forces
a regular eight-vertex torus with six exterior faces and apices
of six and four spokes. Among 21 incidence patterns, the missing
core edge excludes 18 patterns and the three others lie in one
rotation orbit. All 6,912 normalized split expansions violate
edge coface degree two.

[Signed proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472253821)

The same census applies to the incident-pair placement. The remaining
signed routes share a calibrated prefix at the two exterior endpoints.
For planar exterior periods, the signed coefficient at the unique
transverse opposite edge forces every comparison chart to meet the added
triangle in the sparse-anchor residue, so the same calibration applies.

[Both placements and the planar case](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472392879)

## Six-face comparisons with first Betti number three

At exterior boundary rank eight, a six-face minimum two-cone
comparison with first Betti number three requires nine physical
vertices. If an exterior label splits, the projection onto
transverse edges away from that label has rank two. For two
projected triangle rows with disjoint supports, the surviving
layout has triangles meeting only at the split label, which the
original exceptional chart omits.

[Signed face transfers and reused six-label census](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472442374)

The disjoint projected-row layout is impossible in both placements.
In the three-singleton placement the signed cofaces force the
inactive localization to have exactly one transverse edge. Its
closed coherent chain has zero period sum, a contradiction.
The incident-pair layout forces opposite conclusions about a
reverse coefficient of the second edge in that component.

[Disjoint projected rows](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472636427)

In the overlapping layout the projected faces share a regular
label in the actual exceptional chart. Signed reverse periods
give transfer coefficients. The actual boundary of a possible
all-exterior tetrahedron cancels unsupported transfer faces.
The remaining actual mate potentials glue at the common label,
so the corrected area is planar. This closes the exterior-split
six-face case in both placements.

[Overlapping projected rows](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472713008)

A cone-apex split is also impossible. An omitted chart would yield
an eight-vertex comparison on the six original exterior faces.
The four-spoke census makes the odd-incidence edge graph a pair
of triangles. The two universal cone rims would require a
perfect matching in each triangle. With omission excluded, the
signed reverse chains calibrate both added faces at their seam.
Hence a six-face carrier at exterior boundary rank eight has
first Betti number two.

[Cone-apex split and parity argument](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7472785027)

For first Betti number two, a universal apex is impossible on
eight physical vertices. A bare transverse core edge has zero
coefficient in every comparable chart. With a coface on that
edge, a free gauge at the outside label excludes a chart omitting
that label. The four-spoke census then guarantees the matching
calibration for the paired signed reverse chains.

On nine physical vertices with two nonuniversal apices, their
omitted carrier labels must be distinct. For a common omitted
label, the same star edge functional evaluates the anchor terms
and their actual filling boundary. The exterior-split coface
arguments then calibrate the possible transfers.

[Eight vertices with a universal apex](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473037294) · [Common missed carrier label](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473069260)

On nine vertices a universal apex is also impossible. Splitting
a disconnected vertex link would lower first Betti number
while preserving the detecting double cup. Connectedness of
the second rim then forces coface degree two in the omitted-face
residue. The four labelled rim expansions all have rational
triangle boundary matrices of full column rank.

[Nine vertices with a universal apex and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473117266)

With distinct missed labels on nine vertices, a common used
transverse bare edge is necessary and joins the two omissions.
Without it, overlapping nonplanar faces at different star centres
leave two disjoint private sides. Projected vertex-level balance,
the cap, and the signed reverse relations calibrate the same
exceptional mate at both ends. This treats planar and transverse
shared sides, including zero anchor coefficients. On eight vertices
with a bare transverse core edge, two nonuniversal anchors cannot
miss the same core label, by the common-side rerouting argument.

[Distinct omissions require a bare edge](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473444598) · [Eight-vertex bare core edge](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473311695)

The forced bare edge on nine vertices gives a transverse
quadrilateral and two nonplanar exterior faces. Quotienting
the periods by the discrepancy on the bare side forces that
discrepancy to be nonzero. The two anchors cannot supply
mixed cofaces at either face. The original reverse links at
the private sides exclude the incident placement and force
opposite suppliers from the exceptional matching pair in
the other placement. Actual mate compatibility then excludes
both inner labels from its original support, leaving one
transverse edge with nonzero signed period. This is impossible
for the closed localization. Thus every six-face minimum
comparison at this rank must have eight vertices.

[Nine-vertex six-face exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7473658952)

On eight physical vertices with two nonuniversal apices, both
rims have five spokes. An exact census gives one connected
orientable carrier for distinct omissions, and both rims cover
both endpoints of its missing core edge. For a common omission
and a non-bare transverse edge, the actual mate potentials and
the signed coface coefficients rule out both ordinary placements.
Together with the universal and nine-vertex cases, this excludes
six-face minimum comparisons at exterior boundary rank eight.

[Six-face exclusion and exact census](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7474233884)

## Five-face minimum carriers at rank eight

Use the universal carrier anchor to gauge the exterior periods.
If it omits the sole exterior label outside the carrier, make
every edge at that label transverse. The two-face path with
disjoint ends then avoids that label, and the signed reverse links
exclude the path. For three faces with a common transverse seam,
the sum of the reverse chains at one hub pairs with the unique
private edge at the other hub. This excludes the common seam.
The remaining projected bases are three triangles on four labels
or a strip of three triangles on five labels.

[Five-face projected configurations](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7474243971)

Three projected faces on four labels are excluded by a cut of
the four-label carrier. The signed reverse chains on the two
sides have matching ordinary coefficients. The actual cofaces
through the common edge calibrate the exceptional mate in both
ordinary placements.

[Four-label exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7474600294)

The five-label strip leaves one central omitted-label geometry.
The central opposite edge and the signed sum on the right
terminal have the same mixed boundary and the same exceptional
ordinary coefficient. A nonzero primitive discrepancy forces
a route on the central opposite edge between the two mates of
the second anchor through the exceptional ordinary edge. The
original matching triangle gives a full-period equation
incompatible with the independent ordinary periods. This
excludes five-face minimum carriers at exterior boundary rank
eight.

[Strip reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7474869193) · [Central omitted-label exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7475277041)

## Four-face minimum carriers at rank eight

In the three-component shared-side branch both original anchors
cover the common carrier exterior labels. A transverse edge
between two covered labels excludes both original anchor pairs
from its reverse link. For a defective chart the actual mixed
cofaces exclude its two mates, leaving at most one neighbour at
the boundary of the exterior part. Its weight vanishes by
augmentation. The full period, including exterior-exterior
edges, vanishes by integrating the actual spoke potential from
an endpoint of the reverse-link edge.

This excludes components of projected rank at most two,
rank-three bases on four labels, and common-seam bases. The
rank-three strip is excluded by the signed terminal sums and
the opposite private edges. A surviving four-face carrier
requires one connected rank-four transverse component without
a common-seam basis. Gauging at the one possible outside label
from a supplying anchor mate would make the supplied face a
fifth independent planar row. Thus neither original anchor
supplies a mixed coface over a nonplanar exterior triangle.

[Four-face projection reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7476014402)

For the remaining rank-four component, the only connected basis
that can have nonzero full holonomy is `012, 013, 024, 134`.
Its signed mixed suppliers force a chart with at most four spokes
and zero transverse projection. The four planar carrier faces
then fill its detecting comparison, which requires at least six
spokes at each apex.

When the full periods have a primitive, add actual exterior
tetrahedral boundaries to the signed moment filling so every
active face has a mixed coface at one of the chart's mates.
The only obstruction to extending the chart potential lies on
two transverse paths sharing the edge between the two omitted
labels. In the incident placement their private faces require
two disjoint supplier pairs on three labels. In the disjoint
placement the spare neighbour calibrates both private faces and
the full reverse-link period contradicts the original relation.

Together with the earlier exclusions, this rules out exterior
boundary rank eight in both ordinary placements.

[Complete proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7476489217)

## Boundary rank ten with three disjoint active ordinary edges

Exterior boundary rank ten is impossible in the three-component
shared-side branch when the active ordinary edges are disjoint.
The period map on the complete seven-label exterior graph has a
one-dimensional homology kernel. The exact circuit reduction over
4,022 exterior boundary types leaves 28 circuit triples on six
types. The actual normalized charts retain independent filling
coefficients in these tests.

Each retained case has an occupied exterior edge in no exterior
triangle. A simple constituent of its signed reverse link uses
each active matching edge once. The two cyclic orders calibrate
the matching mates modulo the shared path period. The individual
signed triangle boundaries and actual period equations give 300
rational feasibility cases. Z3 and cvc5 both exclude every case.
The proof and replay retain the spare neighbour and possible
all-exterior tetrahedra.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7477638132)

## Boundary rank ten with an incident ordinary pair

The three-component shared-side branch also excludes rank ten
when the third component consists of two incident ordinary edges.
Keeping one representative per component gives the same six
exterior boundary types. Adding the fourth chart of equal
corrected area and imposing its actual shared-mate potential
leaves 1,080 support states.

A simple constituent of the occupied bare reverse link traverses
the two incident ordinary edges consecutively. Both cyclic orders
of the three components determine the relative matching potentials.
The signed boundary equations and period compatibility on every
supporting tetrahedron give 2,160 exact rational feasibility cases.
Both Z3 and cvc5 exclude every case.

Together with the earlier rank exclusions this leaves only
exterior boundary rank nine on the complete seven-label graph.
Adding a missing edge and its free face would raise the rank
to ten with the same original signed charts. Adding a missing
zero-period triangle whose class is independent of the common
chart line would also raise the rank to ten. Every zero-period
exterior triangle therefore has boundary class on that line.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7478002289)

## The rank-nine kernel has two independent simple circuit classes

At exterior boundary rank nine, let L be the common chart line
in the two-dimensional zero-period homology kernel K. If all
simple zero-period circuit classes lie on one line, that line is L.
A representative circuit and a spanning tree on its attached
support determine every relevant potential discrepancy as the
period of a fundamental simple circuit. Its vanishing is therefore
unchanged by quotienting the five-dimensional universal period
space by K/L.

The exact computation covers 3,467 exterior boundary types and
270,762 possible chart lines. The signed reverse-link and support
equations exclude all 31,293 affinely independent representative
triples. This applies in both ordinary placements. The period
kernel must be generated by two independent simple circuit classes.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7478388902)


## Exclusion of the circuit-generated rank-nine planes

At boundary rank nine, each coherent chart has a linear corrected
area map on the line or plane carried by its representative circuits.
Two independent differences must span the cap pencil. The exact
exterior area screen retains 426,194 of 14,298,092 period planes
across 3,467 exterior triangle closures. The signed original chart
equations reduce the list to 375 planes with 506 configurations.

Every remaining configuration has an exterior edge in no closure
triangle with nonzero common chart coefficient. The signed reverse
link of that edge fixes the relative projected potentials at the
ordinary mates. The affine tests retain all the original chart
coefficients, including the independent fourth chart in the incident
placement. The alternating mixed boundary equations exclude all
4,048 rational feasibility instances. Together with the rank-eight,
rank-ten and single-circuit-line exclusions this closes the
shared-side three-component branch. The full twenty-two-vertex
fourfold cup-product problem remains open.

[Proof, exact replay and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7480142337)
