---
bibkey: hantakovamlichova2026milnor
authors: Jana Hantáková and Michaela Mlíchová
year: 2026
title: Universal Realization of Milnor Attractors in Low Dimensions
doi: null
url: https://arxiv.org/abs/2611.15353v1
claim: Section 6.5 asks which one-dimensional continua realize every nonempty closed set as a global Milnor attractor and how the answer changes for homeomorphisms.
strata_touched: []
license: citation-only
triage: anchor
---

# Global Milnor attractors on local dendrites

Let \(X\) be a local dendrite with a full-support Borel probability
measure \(\mu\). For each nonempty closed \(A\subseteq X\), there is a
continuous self-map that fixes \(A\) pointwise and for which
\(\omega_f(x)\) is a singleton in \(A\) for \(\mu\)-almost every
\(x\). Its global Milnor attractor is exactly \(A\). This covers
the local-dendrite case of §6.5, including all dendrites and finite
connected graphs. The full classification of one-dimensional
continua remains open.
[Definitions 2.1–2.2 and the questions in §6.5](https://arxiv.org/abs/2611.15353v1)

Choose a compatible geodesic metric by Bing's convex metrization
theorem. Short geodesics lie in neighborhoods with unique arcs.
Reweight their lengths by an arbitrary continuous function with
values between 1 and 2. The resulting metrics have the same short
arc geometry and induce the original topology.
[Bing's convex metrization theorem](https://doi.org/10.1090/S0002-9904-1949-09298-4)

Call a point of \(X\setminus A\) a tie if minimizing geodesics to
\(A\) start in distinct local directions. There are countably
many branch points and measure atoms. At each such point, fix a
small sphere and a pair of directions meeting it. The first exit
points in either direction range over a compact set. On the set
of weights giving a tie, a positive perturbation on the common
initial arc of one direction raises its minimum path length. A
globally minimizing path in the other direction misses the
perturbation. The pairwise tie condition is closed and has empty
interior, so Baire gives a metric without ties at branch points
or atoms.

The remaining ties form a set \(S\) that is closed off \(A\) and
countable. For closedness, take short initial segments of equal
length along two minimizing paths. Their endpoints stay twice
that length apart in a common tree neighborhood, so the two
directions survive passage to the limit. For countability, each
tie is a strict local maximum of distance to \(A\) on some short
arc joining two points of a fixed countable dense set. Each arc
has countably many strict local maxima. Thus \(\mu(S)=0\).

Fix \(A\cup S\) and otherwise move toward \(A\) along a minimizing
geodesic by half the distance to \(A\cup S\), capped by a fixed
radius small enough for a tree neighborhood. Any split before
the chosen step would itself be a tie, so the step is uniquely
defined. Compactness of the minimizing segments and the
displacement bound give continuity. Iterates follow a minimizing
geodesic and converge in \(A\cup S\). At a tie there are exactly
two local directions. If an orbit approached a tie along one
direction, a minimizing path leaving in the reverse direction
would retrace a positive part of the orbit's geodesic. Removing
the repeated segment would shorten its path to \(A\). Hence
every point outside \(S\) converges to a nearest point of \(A\).
Full support gives exactness: points in a ball of radius \(r/3\)
about \(a\in A\), outside \(S\), converge within distance \(r\) of
\(a\). Every closed set with full-measure basin therefore
contains all of \(A\).
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165)

For homeomorphisms the universal property on local dendrites
holds precisely for a singleton, a circle, or an arc whose
endpoints have measure zero. The global attractor of a
homeomorphism is invariant by minimality. In a dendrite with
two branch points, choose four target points whose medians are
the two branch points. A power of any realizing homeomorphism
must fix both medians and preserve the open component between
them. Its closure avoids the four targets. In a dendrite with
one branch point, prescribing a target in one component at that
point leaves the other components invariant as a set. In each
case full support gives an obstruction of positive measure.

If the space has a loop, its core skeleton is invariant and is
a finite graph. Any complementary component attaches to the
skeleton at a single point. A target in such a component
forces its complement to be invariant. The complement contains
a nonempty open set away from the target. On the core graph
itself, periodic returns to a distinct open edge obstruct a
prescribed interior point unless the graph is a circle.
[Core skeleton and complementary components](https://arxiv.org/abs/1210.6485)

For the arc and circle constructions, split the complementary
intervals at points of zero measure in their middle thirds.
Moving points toward the adjacent endpoint of \(A\) defines a
homeomorphism and gives a limit at distance at most twice the
distance to \(A\) from each nonexceptional point. The splitting
points have measure zero. Arc endpoints are invariant as a
set, so their zero mass is necessary for realizing interior
singleton targets.
[Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165)

A null bouquet of local dendrites also has universal realization
by continuous maps. When the prescribed set contains the wedge
point, the realizing maps fix it and paste across the shrinking
pieces. Otherwise the set meets finitely many pieces, and the
retraction onto their finite bouquet pushes the reference measure
forward with full support. This includes the Hawaiian earring.
If infinitely many pieces contain loops, the wedge point is
the unique point without a dendrite neighborhood. A target in
one complementary component then gives the invariant-complement
obstruction for homeomorphisms.
[Proof of the infinite bouquet extension](https://github.com/the-omega-institute/trureturing-requests/issues/1165)

## Solenoids obstruct universal Milnor realization

Let \(S=\varprojlim(\mathbb T\xleftarrow{d_1}\mathbb T
\xleftarrow{d_2}\cdots)\), where \(d_j\ge2\). For every Borel
probability \(\mu\) on \(S\), there are two points whose pair
cannot occur as a global Milnor attractor of any continuous
self-map. This excludes all such circle solenoids from the
classification in §6.5.

Let \(L\) be the real-flow subgroup. The chosen points \(a,b\)
lie in \(\mu\)-null cosets of \(L\) and satisfy
\(n(b-a)\notin L\) for every nonzero integer \(n\). A continuous
map fixing both points acts by continuous displacement along
\(L\). Approximation of its circle coordinate by a finite
inverse-limit coordinate gives an integer degree and a
continuous lift of the residual. Evaluating the resulting
identity at the two fixed points forces the degree to be the
identity degree at that coordinate. The residual gives the
displacement along \(L\). Related lifts for maps already
homotopic to the identity are developed by Clark.
[Clark, *The Dynamics of Maps of Solenoids Homotopic to the Identity*](https://doi.org/10.1201/9780203910245.ch9)

If an orbit of such a displacement map converges to a fixed
point, a local real lift makes its transverse coordinate
eventually constant, so the orbit started in the fixed
point's coset of \(L\). For an invariant pair, apply this
argument to the square of the realizing map. Its basin lies
in the two specified cosets and has measure zero. The same
basin is meagre, which also rules out the pair as a generic
limit set. The pair is chosen for the given measure.
[Solenoid obstruction proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7323805426)

## Compact connected abelian groups

Let \(G\) be a compact connected metrizable abelian group and
\(\mu\) a full-support Borel probability. Every nonempty closed set
is a global Milnor attractor of a continuous self-map if and only
if \(G\) is a finite or countable product of circles. For those
products a continuous flow fixes the target pointwise and realizes
it as both the global Milnor attractor and the generic limit set
of each positive time map. This resolves the compact connected
metrizable abelian-group case of Question 1.1 and §6.5.
[Hantáková–Mlíchová, Question 1.1 and §6.5](https://arxiv.org/abs/2611.15353v1)

For the exclusion, the countable torsion-free dual of \(G\) is
nonfree and has a nonfree pure subgroup of finite rank. Indeed,
free finite-rank pure subgroups would give an exhaustion by
split inclusions of finite-rank free groups. Dualize such a
nonfree subgroup to get a quotient \(\pi:G\to S\) that is a
non-torus inverse limit of tori with covering maps.

The identity path component \(L\) of \(S\) is the image of the
coherent real lift and is a proper \(F_\sigma\) subgroup.
Finite-coordinate approximation and torus covering lifts write
each continuous map \(G\to S\) as a constant plus a homomorphism
plus a continuous displacement along \(L\). The first torus
coordinate determines the homomorphism, so only countably many
homomorphism terms occur. For any Borel probability on \(G\),
choose two points over null \(L\)-cosets whose difference avoids
the proper inverse images of \(L\) under these homomorphisms.

The square of a map realizing the pair fixes both points. For
its composition with \(\pi\), subtracting the fixed-point
identities shows that the homomorphism term minus \(\pi\) has
image in \(L\). Baire category gives locally bounded real lifts
on this compact image, and subtracting kernel elements gives
small lifts along any sequence tending to the identity. Along
an orbit converging to either point the projected increments
have small lifts, so the transverse coordinate eventually
stabilizes. The basin lies over the two chosen null and meagre
cosets. Both Milnor and generic realization fail for the pair.
[Protorus structure](https://doi.org/10.3390/axioms8030093)
· [Obstruction proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7344244525)

The positive case for finite tori uses the smooth-manifold
construction above. For the countable torus, taper the angular
sections of a domain to a single root in the target. At each
positive height only finitely many angular constraints apply.
The exterior is locally path connected even where a proper arc
first becomes a full circle. This allows rerouting around
finitely many earlier domains and enlarging a seed by a
finite-coordinate diffeomorphism. Measure-null cuts in the
extra circle coordinates let these enlargements cover the
complement up to a null set.

Parameterize each angular section by the interval \([-1,1]\).
For a full circle the endpoints are identified. A scalar flow
decreases the height at a rate proportional to distance from
the boundary. The two identified endpoint lifts agree until
the section becomes a proper arc. At the transition their
common point is on the stationary boundary, so uniqueness
prevents crossing and the flow descends to the torus. Within
the full circle sections the cut position can vary. Fubini
gives a choice for which the cut sets are null, and they are
nowhere dense. All other interior orbits converge to the root.
Glue the slowed flows on the disjoint domains. Domains rooted
in every neighborhood of the target boundary give exactness,
while interior target points remain fixed.
[Countable-torus proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7344438843)

## Countable products of round spheres

For \(X=\prod_{i\ge1}S^{d_i}\) with \(d_i\ge1\), every nonempty
closed subset is both the global Milnor attractor and the generic
limit set of each positive time map of a continuous flow fixing
the target pointwise. This holds for every full-support Borel
probability, with arbitrary dimensions of the factors. In particular
the construction applies to countably infinite products of
\(\mathrm{SU}(2)\).

The tapered-domain construction uses round balls of radius
\(\min(\pi,r c_i t^2)\) in the spherical factors and a Fermi chart
for the height. The ordinary sides admit the same exterior
rerouting as the torus domains. At a full-sphere transition the
exterior near the moving antipode is a ball of radius
\(\pi-r c_i t^2\) at heights below the transition. In a finite
prefix, stereographic cuts of zero marginal mass give Euclidean
coordinates for enlarging domains around compact subsets of the
complement.

Parametrize each ball by a normalized tangent disk. At radius
\(\pi\) its entire boundary sphere maps to the antipode. If two
normalized lifts differ, the largest transition height of their
differing coordinates is a boundary equilibrium of the scalar
height flow. The two lifts give the same orbit above that height,
and uniqueness prevents a crossing in either time direction.
Thus the flow descends through the full-ball identifications.
Rotating the antipode in each full sphere section lets Fubini
exclude the bad cuts for an arbitrary reference measure. The
disjoint tapered domains then give exact realization as in the
countable-torus construction.
[Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7345836272)

## Products of compact rank-one symmetric spaces

A countable product of positive-dimensional compact rank-one
symmetric spaces has universal Milnor and generic realization.
Every nonempty closed target is realized by all positive time
maps of a continuous flow fixing it pointwise, for each
full-support Borel probability. The factors may be round spheres,
real, complex or quaternionic projective spaces, and Cayley
projective planes, with arbitrary mixtures.

Normalize the diameters \(D_i\) between \(\pi/2\) and \(\pi\).
A factor has injectivity radius equal to its diameter. Its cut
locus is a smooth submanifold and the distance to that locus
is \(D_i\) minus distance to the center. The exterior of an
almost full radial section is therefore a tube around the
cut locus. At a transition, that tube gives the same local
path connectedness and rerouting as the sphere construction.
The complement of a cut locus is a Euclidean chart. Haar
translations let us choose such charts of full marginal
measure for finite-prefix engulfing.

At full radius, distinct tangent boundary parameters may
represent the same cut point. Two such lifts agree in all
full sections above their largest differing transition.
The corresponding cut point at the transition lies in the
closure of the exterior, so the scalar height flow has zero
velocity there. Uniqueness gives a common orbit on the
quotient. Small isometry shifts in the full sections move the
cut loci. For each fixed point their incidence has zero Haar
measure, and Tonelli gives moving cuts of zero mass for the
fixed reference measure. The resulting good orbits converge
to the dense target roots, as in the sphere-product proof.

[Blaschke geometry and cut loci](https://arxiv.org/abs/1309.1326)
· [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7346548776)

## Countable products of closed manifolds

Let \(X\) be a countable product of compact connected smooth
manifolds without boundary. For every full-support Borel
probability and every nonempty closed target, a continuous
flow fixes the target pointwise and realizes it as the global
Milnor attractor and generic limit set of every positive time
map. On a common conull residual set, the forward trajectories
converge to single points of the target.

In each positive-dimensional factor, take a finite smooth
triangulation and glue copies of the top simplices along a
spanning tree of their dual graph. Attaching one simplex across
an exposed facet at a time realizes the result as a convex
polytope. Its interior maps homeomorphically onto the complement
of a finite lower-dimensional subcomplex of the manifold. The
remaining identifications occur on the polytope boundary.
Near a point of this subcomplex, a saturated open collar uses
a path-connected neighborhood in the subcomplex and all its
nearby radial representatives. This collar gives the exterior
path connectedness needed when a section becomes full.

Use scaled copies of the polytopes in the tapered domains.
Only finitely many centers need to move to put the taper inside
a ball tangent to the target. At a full-section transition,
points of the boundary subcomplex approached from lower
heights are exterior to the taper. The scalar height field
therefore vanishes on the first transition where distinct
radial lifts could separate. This gives the two-sided flow on
the quotient. Small smooth point motions with submersive
parameter evaluations allow each moving boundary subcomplex
to be chosen null for the given measure by Tonelli. The finite
prefix enlargement uses the open convex charts, and the
resulting domains can be packed and glued as before.

[Whitehead, smooth triangulation](https://doi.org/10.2307/1968861)
· [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7347434682)

The same realization holds for finite and countable products
of compact connected PL manifolds without boundary, including
factors without a smoothing. A combinatorial triangulation
gives the same convex polytope model. In its intrinsic
polyhedral length metric, the beginning of a minimizing
geodesic is straight in the Euclidean simplex realization.
The initial segment lies in a simplex containing the root
and attains the ambient Euclidean lower bound. Thus a PL
height chart and finitely many local translations give the
same tangent-domain construction.

For the null cuts, use compositions of coordinate maps
\(y\mapsto y+\chi(y)v\) with a Lipschitz bump equal to one
on a smaller box. For small vectors they are bi-Lipschitz
and extend by the identity. For each fixed point, one chart
block of the inverse composition acts by an ordinary
translation when the other parameters are fixed. The cut
subcomplex is null for full-dimensional Hausdorff measure,
and all fixed maps in that composition preserve those null
sets. Fubini and Tonelli yield the moving cuts of zero mass
for the given reference measure. The two-sided quotient and
exactness proofs then carry over.
[Proof for PL manifolds and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7348093011)

## Compact topological manifolds

Let \(M\) be a compact connected topological manifold with
a full-support Borel probability \(\mu\). If
\(\mu(\partial M)=0\), every nonempty closed \(A\subset M\)
is the global Milnor attractor and generic limit set of
every positive-time map of a continuous flow fixing \(A\)
pointwise. This includes all closed topological manifolds and
allows atomic and singular measures in the manifold interior.

In one coordinate chart, take a ball in the complement
tangent to \(A\) at a nearest point. A family of quadratic
tapers fits inside the ball, with pairwise disjoint
boundaries off the root. The relative frontiers permit
finite obstacle rerouting, and chart-supported translations
enlarge the tapers around boxes from a finite atlas. Null
coordinate cuts control the mass of the boxes. The packed
interiors are conull and dense in the complement, and their
roots are dense in the target boundary. A scalar flow on
each normalized taper fixes its frontier and guides its
interior to the root.

In a boundary chart the taper has linear inward margin
in the half-space and stays in the manifold interior at
positive height. Conversely, when \(\mu(\partial M)>0\),
every self-homeomorphism has a positive-measure invariant
boundary, which prevents a singleton in the manifold
interior from being a global Milnor attractor. Thus zero
boundary mass characterizes universal homeomorphic and
flow realization on compact connected topological manifolds.
[Full proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7348515891)

## Smooth semiflows on manifolds with boundary

On every compact connected smooth manifold \(M\), every
full-support Borel probability and nonempty closed target
\(A\) admit a smooth forward semiflow fixing \(A\).
Each positive-time map has \(A\) as its global Milnor
attractor and generic limit set, including for positive
reference mass on the manifold boundary. For a
disconnected compact smooth manifold, the corresponding
smooth self-map statement follows componentwise.

A tube from a target root can end at a transverse disk
in the manifold boundary. The cap interior belongs to the tube's relative interior
in the ambient manifold. The forward vector field points
inward there. This allows boundary mass to enter the
basin. When a protected tube separates a remaining
component, its accessible lateral side leads back to
the root and provides an adjacent direction for a new
tube. The construction handles the two distinct lateral
sides in dimension two. Nested half-space boxes retain
boundary mass during packing. Flat local fields can be
scaled to sum smoothly, giving smooth time maps.
[Full proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7348920965)

## Semiflows on topological manifolds with boundary

Every compact connected topological manifold \(M\) admits
a continuous semiflow fixing any prescribed nonempty closed
\(A\) and realizing it as the global Milnor attractor and
generic limit set of every positive-time map for any given
full-support Borel probability. Each time map is a
topological embedding. The construction allows positive
mass on the manifold boundary.

In a shrinking coordinate tube at an accessible root,
an explicit quotient collapses a short axis arc to the root
and is a homeomorphism off that arc. A full chart ball or
a chart half-ball first touching the arc becomes an embedded
rooted domain with the same relative interior away from the
root. In a half-ball, the interior of the flat face can
move into the manifold interior. Successive domains supply
open basins with roots in every neighborhood that needs one.
Small chart compressions and the Baire theorem concentrate
the measure on these domains in both the interior and
boundary strata. Local scalar semiflows then give exact
realization. A two-sided flow fixing the boundary pointwise
is available for a specified \(A\) precisely when
\(\mu(\partial M\setminus A)=0\).
[Full proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7349368003)

## Homeomorphic Milnor attractors on compact manifolds

Let \(M\) be a compact connected topological manifold with
full-support Borel probability \(\mu\). A nonempty closed
\(A\subset M\) is the global Milnor attractor of a
self-homeomorphism if and only if every connected component
of \(\partial M\) with positive \(\mu\)-mass meets \(A\).
Under this condition a continuous two-sided flow fixes \(A\)
and realizes it as both the Milnor attractor and the generic
limit set at every positive time.

Any homeomorphism preserves its minimal Milnor attractor and
permutes the finitely many boundary components. A boundary
component disjoint from the target lies in a closed invariant
cycle disjoint from it. Positive mass on such a component
precludes a full-measure basin.

For sufficiency, use rooted domains on boundary components
meeting \(A\) and extend their flows into a collar with
thickness tending to zero at the frontier. The collar domains
are locally finite in the manifold interior. Their top faces
provide exterior tubes to the roots, allowing the remaining
interior to be filled by the rooted chart-ball construction.
Concentration acts separately on the two strata and preserves
each boundary component. Separate time rescalings on compact
domains give uniformly convergent gluing on bounded time
intervals, and the open root basins force exactness.
[Full proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7350110747)

## Finite-dimensional compact homogeneous spaces

Let \(X=G/H\) have finite covering dimension, where \(G\) is a
compact connected metrizable group and \(H\) is closed. Write
\(D=\overline{[G,G]}\) and \(A=G/(DH)\). For any full-support Borel
probability on \(X\), universal Milnor realization is equivalent
to \(A\) being a torus, with the point allowed. In this case \(X\)
is a smooth compact homogeneous manifold, and the existing flow
construction gives simultaneous Milnor and generic realization.
The classification also applies to connected compact metrizable
spaces with a transitive compact group action. The identity
component is already transitive, as the quotient by its orbits
is both connected and a homogeneous quotient of a profinite group.

In arbitrary dimension, if \(A\) is outside the products of
circles, choose a finite-rank nontorus quotient \(S\) of \(A\).
Any continuous map from \(X\) into \(S\) is a constant plus a
homomorphism through \(A\) and a continuous displacement along
the identity path component of \(S\). On finite Lie stages, a
torus-valued map has a homomorphism term because its induced
map on fundamental groups kills the finite contribution from
the commutator group. To descend to \(X\), pull back along
\(G\to X\). Right translation by an element of \(H\) changes a
normalized real lift by a constant. Iterating the translation
and using boundedness makes this constant zero, so both terms
descend. The abelian proof then supplies two prescribed points
whose basin would have to lie over two null and meagre path
component cosets. This rules out both forms of realization.

For the finite-dimensional converse, write \(X\) as an inverse
limit of homogeneous quotients of compact Lie groups. The
Madison–Mostert lifting theorem gives local sections of the
projections, so the dimensions of the Lie quotients are bounded
by \(\dim X\). The dimensions eventually stabilize, and from
then on the bonding maps are finite coverings. The identity
component of the kernel of the first stabilized Lie projection
acts trivially on each subsequent finite fiber and hence on
\(X\). After factoring out this kernel, the acting group
has a totally disconnected normal subgroup with Lie quotient.
The compact group structure theorem then supplies a finite-rank
abelian factor \(B\) and a semisimple compact Lie factor. Divide
\(B\) by its intersection with the lifted stabilizer. The
remaining stabilizer injects into the semisimple factor, so
its projection to the abelian factor is a compact Lie group.
The quotient by that projection is \(A\). When \(A\) is a
torus, the abelian factor is a Lie group by the Lie extension
criterion. Thus \(X\) is a homogeneous manifold.

[Madison–Mostert and compact group structure, Hofmann–Kramer, Theorems 2.7–2.8](https://arxiv.org/abs/1301.5114)
· [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7345304954)

## Graph-like continua and finite attachments

Every graph-like continuum admits simultaneous Milnor and
generic realization for any full-support Borel probability.
For each nonempty closed \(A\), a continuous map fixes \(A\)
pointwise and converges to points of \(A\) on a single conull
residual set. The measure may have atoms.

More generally, take a local dendrite and a null family of
local dendrites attached along nonempty finite sets. Retract
the pieces disjoint from \(A\) into the core, using short paths
between the attachment points. On the retained continuum, each
point outside \(A\) has a tree neighborhood. The weighted
geodesic construction applies there and avoids ties at every
atom of the pushed-forward measure. The pullback of the
countable tie set is null and meagre. The nearest-target
property gives exact equality of both attractors with \(A\).

A graph-like continuum admits a spanning dendrite. The deleted
open edges have null diameters, and each attaches at its two
endpoints. This yields the finite-attachment description.
The arc with semicircles over all complementary intervals of
the Cantor set gives an example without a dendrite neighborhood
at any point of the Cantor set. Its homeomorphisms cannot realize
a singleton in an open edge because the closed complement of
that edge would be invariant and contain open sets.
[Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7326114765)

## Universal realization on one-dimensional Peano continua

Every nonempty closed subset of a one-dimensional Peano
continuum is simultaneously realizable as a global Milnor
attractor and a generic limit set. For each full-support
Borel probability, the realizing map fixes the target
pointwise. Its basin is a conull dense \(G_\delta\), and
every orbit in the basin converges to a point of the target.
This includes the Menger curve and the Sierpiński carpet.

Martin and Tymchatyn construct a Peano retract containing
the target with local graph neighborhoods in its complement.
Their construction supplies the topological input to the
locally dendritic complement lemma.
[Martin–Tymchatyn, §3](https://doi.org/10.2140/pjm.1980.89.147)

An alternative proof starts with a locally finite cover of the complement of multiplicity
two and chooses countably many pairs of nearby target anchors.
For each pair, a perturbation penalizing paths off one
minimizing arc makes that arc the unique geodesic.
Baire's theorem makes the choices simultaneous. Two
such arcs have connected intersection, so their union
has finite graph neighborhoods away from the target,
where only finitely many arcs occur.

Interpolating along the arcs gives a Peano subcontinuum
after adjoining the full arcs, whose diameters tend to
zero. A second multiplicity-two interpolation retracts
the ambient space onto it. The weighted-geodesic
construction on the locally dendritic complement then
applies to the pushed-forward measure. The exceptional
fibers are closed and null individually, and their
countable union is meagre by full support.
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7326741850)

## Locally connected peripheral saturation on the Sierpiński carpet

Let \(X\) be a Sierpiński carpet and \(A\subseteq X\) a
nonempty closed target. Its peripheral saturation \(B\)
is the union of \(A\) with all peripheral circles that meet
\(A\). If \(B\) is locally connected, there is a homeomorphism
fixing \(A\) pointwise for which every forward orbit converges
to a point of \(A\). Each neighborhood of each target point
receives limits from a nonempty open set of starting points.
Thus \(A\) is the exact global Milnor attractor for every
full-support Borel probability and the exact generic limit set
of the same homeomorphism. Every compact locally connected
\(A\), with any finite number of components, satisfies the
saturation hypothesis by the nullness of the added circles.

Each complementary domain of \(B\) has finitely many ends.
Use a simply connected Riemann collar at each nondegenerate
end and keep point ends as punctures. The model closure maps
onto the original closure with totally disconnected fibers.
This makes the lifted carpet holes a null family. At an added
peripheral gap the unique active exterior side and its
connected half-disk neighborhoods make the fiber a singleton.

Collapse the ordinary holes by Moore's theorem and draw a
Jordan curve through a chosen target point on each model
boundary component. Arrange the distinguished boundary
disks to touch it from the same side. A relative Baire
argument avoids the collapsed ordinary holes, so the curve
lifts. Use prime-end disks on the two faces with the same
direction of motion along the common curve. The two maps
agree on the seam and fix every nonsingleton fiber. Nullness
of the complementary domains allows their descents and
inverses to paste continuously. Open interior basins give
exactness for both measure and category.

The conclusion also holds when the actual saturation
decomposes as disjoint compact \(B_0\cup P\), with \(B_0\)
locally connected and \(P\) zero-dimensional. The points of
\(P\) belong to the target and are buried. Planar Alexander
duality leaves each complementary domain connected after
its compact puncture set is removed. Moore–Kline places
these punctures on the same Jordan seam, keeping the finite
boundary disks tangent on one side. The previous descent and
exactness arguments then apply.
[Hantáková–Mlíchová, §6.5](https://arxiv.org/html/2611.15353v1) · [Complete reviewed proof and Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7356842383)

## Exact attractors on a peripheral or buried circle of the carpet

Let \(X\) be a Sierpiński carpet, \(C\) a peripheral circle
or a Jordan curve in \(X\) disjoint from every peripheral
circle, and \(A\subseteq C\) nonempty and closed. There is
a homeomorphism of \(X\) fixing \(A\) pointwise for which
every forward orbit converges to a point of \(A\). Each
open arc of \(C\) that meets \(A\) receives limits from
a nonempty open subset of \(X\). Thus the exact Milnor
attractor for every full-support probability and the
exact generic limit set are both \(A\).

An increasing interval homeomorphism fixes the lifted
target and moves each complementary interval toward
its right endpoint. Blow up an invariant countable dense
set of boundary coordinates to intervals. A skew
translation along the plane descends to a disk whose
right boundary records the interval dynamics. The
translation preserves a dense, null family of open
Jordan disks chosen inside those intervals. Each orbit
of a disk shrinks in both directions, so the remainder
is a carpet. The prescribed boundary identification
extends by Whyburn's construction. On a buried Jordan
curve the two side carpets use identical boundary
dynamics and the homeomorphisms paste together.

[Whyburn, Lemma 1 and Theorem 3](https://doi.org/10.4064/fm-45-1-320-324)
[Complete proof](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7354150746)

The same conclusion holds for every nonempty compact
zero-dimensional set in the carpet disjoint from all
peripheral circles. Collapse the closed complementary disks
by Moore's theorem. The given set maps homeomorphically
onto a zero-dimensional set in the quotient sphere.
Moore–Kline places its image on a Jordan curve. A relative
Baire argument moves the curve off the countably many
collapsed disks while fixing the target, so the curve
lifts to a buried Jordan curve containing the original set.
[Zero-dimensional target proof](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7355359409)

## Exact attractors for compact zero-dimensional carpet targets

Let \(T\) be any nonempty compact zero-dimensional subset of a
Sierpiński carpet \(X\). There is a homeomorphism fixing \(T\)
pointwise for which every forward orbit converges to a point
of \(T\). Its exact global Milnor attractor for every
full-support Borel probability and its exact generic limit set
are both \(T\).

Fill every peripheral disk whose boundary meets \(T\), and
adjoin those disks to \(T\). The resulting compactum has
locally connected components with null diameters. In each
complementary domain, collapse the components of its
complement to points. The resulting zero-dimensional set lies
on a Jordan curve by Moore–Kline. Recover the components one
at a time, using the relative crosscut construction in the
exterior prime-end annulus of each component. The projected
changes are summably small at each earlier quotient level.
The limit is a continuous image of a circle that can repeat
points of \(T\) and is locally an embedded arc elsewhere.
A single transverse crossing separates its two local sides.
A relative Baire argument avoids the collapsed ordinary
holes before lifting the curves to \(X\).

The resulting faces have locally connected boundaries and
null diameters. The prime-end maps have singleton fibers off
\(T\), and the prescribed disk-carpet homeomorphisms fix all
fibers over \(T\). Prescribing the same drift on each shared
gap gives compatible maps. Open interior basins in the faces
establish exactness for both measure and category.

Finite-contact targets also admit a single Jordan curve with
all marked disks on one side. With infinitely many circles
this need not hold. Lens disks across the gaps of an
equatorial Cantor set fill the equator. A Jordan curve
through that Cantor set and a point on each side of the
equator cannot put all the lens interiors on one side.

[General proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7358744465)
[Finite-contact proof](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7358510776)

## Exact attractors for buried continua

Let \(A\) be any nonempty continuum in a Sierpiński carpet
\(X\) that is disjoint from every peripheral circle. There is
a homeomorphism of \(X\) fixing \(A\) pointwise. For each
component \(U\) of the sphere minus \(A\), the orbit of
every \(x\in X\cap U\) has omega-limit set exactly
\(\partial U\). Its exact global Milnor attractor for every
full-support probability and its exact generic limit set
are both \(A\). This includes buried pseudo-arcs, for which
the complement is connected and every orbit starting outside
\(A\) has all of \(A\) as its omega-limit set.

Parametrize each simply connected complementary domain by
a disk. Conjugate a plane translation through radial bands
that complete slow turns at conformal radii tending to one.
Each level curve approaches the entire geometric boundary
in Hausdorff distance. Bounded translations move points
vanishingly far near that boundary, without requiring a
continuous Riemann boundary extension. Lift a dense family
of small disks from the translation's orbit cylinder to
obtain an invariant carpet model.

To transfer the dynamics, collapse peripheral disks and
use Youngs' approximation on compact annuli to transfer a
fine triangulation to each quotient. Perturb the skeleton
off the collapsed points and lift it. The prescribed
Whyburn boundary theorem matches the corresponding disk
carpets. Mesh tending to zero at the target keeps the
matching continuous there. Across distinct complementary
domains, displacement is controlled by the null diameters
of the original and model holes. This gives global pasting
even when the complementary domains themselves have
nonvanishing diameters.
[Complete proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7359930391)

## Universal realization by carpet homeomorphisms

Every nonempty closed subset \(A\) of a Sierpiński carpet is
the exact global Milnor attractor for every full-support Borel
probability and the exact generic limit set of one homeomorphism.
The homeomorphism fixes \(A\) pointwise and every omega-limit
set is contained in \(A\). Every neighborhood of a point of
\(A\) receives singleton limits from a nonempty relatively open
set of starting points. The singleton can be chosen the same for
all those starting points when the neighborhood misses the
relative interior of \(A\). This settles the Sierpiński carpet case
of the one-dimensional classification and homeomorphism questions
in §6.5.

In the Moore quotient by the unmarked disks, connect the
peripheral saturation by minimum-distance bridges between nested
finite clopen chain classes. Cut minimality keeps the open bridges
disjoint. Exterior collar deformations route each bridge endpoint
on a marked gap to an endpoint in \(A\). A relative Baire
perturbation keeps all bridges away from the collapsed holes. The
result is a continuum with locally isolated Jordan arcs outside
\(A\) on its complementary boundaries.

Each complementary domain has ideal boundary arcs over its regular
sides. Prescribe the same physical flow on both sides of a bridge.
A translation in half-plane coordinates produces strips with
singleton physical limits. Angular limits on those strips suffice
for the invariant null family of holes. One continuous time change
controls the displacement near \(A\), including at nontrivial
prime-end impressions. Relative Whyburn matching transfers the
invariant model to the original carpet, fixing the boundary of every
region. The matching uses Youngs approximation on compact annuli
and the prescribed-boundary version of Whyburn's theorem on disk
carpets inside the lifted triangles.
[Iwaniec–Onninen, Theorem 2.1](https://arxiv.org/abs/1505.06439)
[Dijkstra–Visser, Theorem 2.3](https://doi.org/10.4064/fm207-1-1)

[Complete proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7361103026)

## Milnor attractors on the Menger curve

For every prescribed finite nonempty subset \(A\) of a Menger
curve, one homeomorphism fixes \(A\) pointwise and every forward
orbit converges to a point of \(A\). Each point of \(A\) has a
nonempty open basin. Thus \(A\) is both the exact global Milnor
attractor for every full-support Borel probability and the exact
generic limit set.

Use a finite target in the invariant carpet model. Its ordinary
peripheral disks are translated in doubly infinite null families
and each witness strip contains one of the disks. Attach a null
family of Menger copies to the ordinary peripheral circles and
shift each copy along with its attaching circle. Each orbit in
a copy stays asymptotic to a seam orbit, and the copy off its
seam supplies an open witness. The attached space is a
one-dimensional Peano continuum without local cut points or
planar neighborhoods, so Anderson's characterization applies.
Mayer–Oversteegen–Tymchatyn extension transports the fixed target
by conjugacy.

For a closed non-locally-separating set homeomorphic to a compact
subset of a circle, use a copy of the target on the outer circle
of the standard carpet. The outer circle is non-locally-separating,
as seen by deleting its sides from the local grid skeletons. The
action transfers by the same attachment, with every omega-limit
contained in the target and an open singleton witness for every
target neighborhood. The one-point case follows from Levitt's proper
action on the complement of the point.
[Finite targets](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7362128355)
[Non-locally-separating circle targets](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7362326452)
[Levitt, §4](https://www.mathnet.ru/eng/tm/v244/p305)

### Zero-dimensional targets and boundaries

Every nonempty closed zero-dimensional subset \(A\) of a Menger
curve has the same global realization, even when its embedding
separates the curve. Every forward orbit converges to an individual
point of \(A\). In each neighborhood of a target point, there is a
singleton approached from a nonempty open set of starting points.

Replace each open component of the complement by its Freudenthal
end compactification. It is a Menger curve with a zero-dimensional,
non-locally-separating end set. Nested connected closures assign
every end a single point of \(A\). The end dynamics fixes the end
set pointwise, so it descends through this endpoint map. Distinct
component closures are null, since any nondegenerate Hausdorff
limit would be a continuum inside \(A\). This gives a global
pasting, and the local open witnesses descend through the dense
open complementary components. The same proof applies when the
boundary of \(A\) is zero-dimensional. It uses the identity on the
interior, where each starting point has its own singleton limit.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7362440149)

### Graph-embeddable closed targets

A nonempty closed non-locally-separating subset that embeds in a
finite graph can be fixed pointwise and realized as the exact global
Milnor attractor for every full-support measure and the exact generic
limit set by the same Menger-curve homeomorphism. Every orbit converges
to an individual target point in each time direction. The class
includes disconnected targets and nonplanar finite graphs.

Take a finite graph containing the target and a one-ended half-plane
grid. The grid translation supplies the motion toward infinity. On
edge gaps of the target, the graph coordinate flows toward an endpoint.
A monotone staircase gives positive-width strips with shared limits
at a dense set of target labels. Put a null family of moving holes
inside the rectangular faces and attach Menger copies along their
boundaries. Grid tails stay connected locally at infinity after path
detours around the holes. This keeps the target non-locally-separating
and lets the prescribed embedding be recovered by the
Mayer–Oversteegen–Tymchatyn extension theorem.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7363586712)

### Non-locally-separating Peano continua

Every nonempty closed nowhere dense non-locally-separating Peano
continuum in a Menger curve is a prescribed target for the same
measure and category realization. The forward and backward limits
of each orbit coincide at a point of the target.

Choose geodesics consistently by lexicographic minimization of their
arclength integrals. Their pairwise intersections are connected,
so finite unions can be subdivided into graphs. An increasing
sequence of such graphs approximates short paths near the target.
Over each successive row of the half-plane grid, use its finite
approximation. The staircase coordinates are the identity at grid
vertices, allowing neighboring rows to use different graphs.
The local paths persist after detours along the moving hole circles.
The null Menger attachments then give the prescribed realization.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7363800891)

### Arbitrary non-locally-separating closed targets

Every nonempty closed nowhere dense non-locally-separating subset
of a Menger curve is a prescribed target for the same simultaneous
measure and category realization. The target can be disconnected
or fail to be locally connected. Every point converges to a target
point in each time direction, and the two limits can differ.

Add short free edges between points of successive finite nets of
the target. The path metric is comparable to the original metric
on those net points, and its compact completion adds only their
limits in the target. Move points of each extra edge toward its
endpoint. Chosen geodesics between target points traverse each
extra edge in full, so the finite graph approximations remain
invariant under this motion. The staircase lifts the edge motion
on all grid layers, and its quantile is the identity at the grid
vertices. This gives compatible maps on neighboring grid layers
and null disk orbits in either time direction. The original closed
target remains non-locally-separating after the null Menger
attachments and can be identified with the prescribed embedding.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7364048899)

### Locally separating targets with finitely many local approaches

Let a nonempty closed target have arbitrarily small ambient
neighborhoods at every boundary point whose complements of the
target have finitely many connected components. One homeomorphism
of the Menger curve fixes the prescribed target pointwise and
realizes it for every full-support probability and for category.
Every orbit has a singleton limit in each time direction.

For each complementary component use the Mazurkiewicz distance,
defined by the infimum of diameters of connected sets joining
two points within the component. The finite approach hypothesis
gives a compact completion. Its resolved neighborhoods have
connected complements of the added boundary, and the projection
onto the original component closure has zero-dimensional fibers.
Dimension lowering and Anderson's theorem identify the completion
as a Menger curve. Its added boundary is non-locally-separating.
The realizing dynamics descends through the projection and pastes
over the finitely many component closures. The same argument applies
to a null family of closures if each component is finitely connected
at its boundary.

Identifying two disjoint non-locally-separating copies of a
nondegenerate Peano continuum in a Menger curve produces examples
with a locally separating target and connected complement.
[Björn–Björn–Shanmugalingam, Theorem 1.1](https://arxiv.org/abs/1311.5122)
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7365978166)

### Exact obstruction to compact boundary resolution

For a proper connected open domain of a Menger curve, Property S,
the existence of finite connected covers of arbitrarily small
ambient diameter, is equivalent to a compact Menger resolution with
non-locally-separating remainder and a continuous map back to the
original closure restricting to the identity on the domain.

In the standard Menger cube, take the closed target given by
the plane slices at first coordinate zero and the negative powers
of three, restricted to second coordinate at least one half.
It is nowhere dense, one-dimensional and locally separating.
The complement component containing the bottom edge contains
points at the top of infinitely many vertical segments. Any
connected subset joining two such points must cross one of the
slices below its target part, giving ambient diameter at least
one half. This precludes every compact non-locally-separating
boundary resolution over that component. The actual dynamics
for this prescribed target remain an open question.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7366244387)

### Winding obstruction to proper dynamics on the slit-comb

For the preceding slit-comb target in the standard Menger cube,
the loop around the deleted square \( (1/9,2/9)^2 \) in the
bottom face gives a circle-valued winding map \(p\). The map has
degree one on that loop, and its image on points with second
coordinate greater than one third lies in an open semicircle.
If a target-preserving homeomorphism has an iterate whose
composition with \(p\) is homotopic to \(p\), infinitely many
iterates of the compact loop meet the same compact subset of
the complement. Thus every proper cyclic action on the
complement has an infinite orbit of this homotopy class and
uniform displacement at least one eighteenth for every
nonzero iterate.

The raw inner-diameter completion is itself not locally
compact over the foot of the limiting slit, and the projection
omits its upper part. The general Milnor realization question
for the slit-comb remains open.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7367136141)

## Nonplanar spaces with no singleton homeomorphism realization

Attach \(k\ge 2\) carpets to a Menger core along disjoint embedded
circles, using one peripheral circle from each carpet. The resulting
one-dimensional Peano continuum has no local cut points. Its planar
open locus has exactly \(k\) components, with closures the attached
carpets. Every homeomorphism therefore permutes these compact
regions. Each has nonempty interior, and a power preserves it.
For a singleton outside one of the regions, every orbit starting in
that region has an omega-limit point there. The singleton basin thus
misses a nonempty open set for every homeomorphism. The Menger core
itself can be realized by applying the peripheral-circle attraction
inside each carpet and fixing the core.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7361744492)

## Smooth flow realization on closed manifolds

On a closed connected smooth manifold of any dimension,
every nonempty closed subset is simultaneously realizable
as a global Milnor attractor and a generic limit set for
any given full-support Borel probability. An autonomous
smooth vector field fixes the target pointwise, and
every positive time map realizes it. The basin is
conull and residual, with convergence to individual
target points.

Finite packings cover arbitrarily large measure in
the open complement of the target. Each packed body
is enclosed in a domain that touches the target at
one point. In dimension at least two, paths can be
rerouted around the finitely many earlier domains,
so a compactly supported diffeomorphism can enlarge
a new domain around the next body. Choosing its
boundary from a nested family makes the boundary
null outside the target even for singular measures.
Iteration covers the complement up to a null set.
A positive time change of the local flows extends
them to a single smooth field by a convergent series
of bump fields. Taking roots in every neighborhood of
the target boundary gives exactness for both notions.
The circle uses one null splitting point per gap.

This gives affirmative answers on closed connected
manifolds to the high-dimensional and differentiable
realization questions in §6.5. A single field works
for any specified countable family of full-support
probabilities by using their positively weighted mixture.
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1165#issuecomment-7326941261)

## Universal realization on the Hilbert cube

For each full-support Borel probability on the Hilbert cube
\(Q=[0,1]^{\mathbb N}\), every nonempty closed subset \(A\) is
the global Milnor attractor and generic limit set of every
positive time map of a continuous flow of homeomorphisms
fixing \(A\) pointwise. On a conull and residual set, each
forward orbit converges to one point of \(A\). This determines
\(\mathcal H(Q)\) in §6.5 for arbitrary full-support measures,
including measures with atoms.

Controlled Z-set unknotting and Baire category first give
coordinates in which the pseudointerior has full measure.
A tapering coordinate box can be based at a point of \(A\)
by working inside a ball tangent to \(A\). Each positive
section restricts only finitely many coordinates. The
exterior of finitely many such boxes stays path connected
within each complement component in the pseudointerior.
Finite-coordinate homeomorphisms can therefore enlarge a
box to contain any compact part of a protected coordinate
cylinder in that component. Nested box families allow the
boundary off the root to be chosen null.

These enlargements cover the complement up to measure zero
with disjoint relative interiors and roots dense in the
target boundary. The local flows decrease the section
coordinate and are slowed before gluing. The open sectors
at the chosen roots witness minimality for both attractors.

[Anderson–Chapman, controlled Z-set unknotting, Theorem 6.1](https://doi.org/10.2140/pjm.1971.38.281)
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1216)

An alternative construction gives pairwise disjoint invariant
open basins whose union in \(Q\setminus A\) is dense and
conull. All points in each basin converge to its root in
\(\partial_Q A\), and the flow fixes every point outside that
union. For this construction, Z-set unknotting models the
frontier of a tapered domain by a fixed Z-set in a convex
Hilbert cube carrying an explicit flow. Baire category then
gives a homeomorphism fixing \(A\) that moves the reference
measure off the exceptional set in the complement. The
measure argument uses small cylinder boxes with a one-sided
coordinate, so it applies to arbitrary mass on ambient faces.

For a nonempty closed Z-set \(A\subset Q\), a homeomorphism
fixing \(A\) pointwise can have \(\omega(x)=A\) almost
everywhere exactly when \(A\) is a singleton or \(A\) is
connected and null. An ambient coordinate change places
\(A\) in an end face. A path with cluster set \(A\) and a
slowed clock give a continuous flow whose positive time maps
have the required discrete omega-limits. Relative measure
concentration makes the open common basin conull in the
complement.

For a general closed target and the identity restriction,
each component of \(Q\setminus A\) must have boundary \(A\).
A point in a component can accumulate on \(A\) only in that
component's boundary, which is preserved when components
are permuted. Thus connectedness and nullity alone are
insufficient. The union of two disjoint vertical segments
and the horizontal segment joining their lower endpoints in
\([0,1]^2\), times the unrestricted cube tail, gives a
connected null counterexample for product uniform measure.

[Keller's theorem for compact convex Hilbert cubes](https://doi.org/10.1007/BF01455844)
[Oxtoby–Prasad, homeomorphic measures in the Hilbert cube](https://doi.org/10.2140/pjm.1978.77.483)
[Complete proofs and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1216#issuecomment-7335154693)

## Compact Hilbert cube manifolds

Let \(X\) be a nonempty compact metrizable Hilbert cube manifold
and let \(\mu\) be a full-support Borel probability. A closed
target \(A\) is the global Milnor attractor of a homeomorphism
of \(X\) precisely when \(A\) meets every connected component.
In the affirmative case a continuous flow fixes \(A\) pointwise
and realizes it as both Milnor attractor and generic limit set
for all positive time maps. The complement has a dense conull
union of disjoint invariant open basins, with each orbit in
one of them converging to its root on \(\partial_X A\).

The cube construction localizes to compact chart boxes. In
each complement component a nearest-point segment in a box
provides a Z-arc to the target. The exterior of a tapered
domain remains path connected, and a displaced frontier arc
allows the same root to be reached again. Supported
homeomorphisms move domain interiors into any prescribed open
set. Baire category then gives relative measure concentration
on the union of the interiors. Disjoint compact cores from
finitely many coordinate charts allow the small box
compressions to handle arbitrary Borel measures. For necessity,
a homeomorphism permutes the finitely many clopen components,
and every orbit accumulates in its starting component.

If \(X\) is connected and \(A\) is a nonempty closed Z-set, a
homeomorphism fixing \(A\) pointwise realizes \(A\) as the
common \(\omega\)-limit almost everywhere precisely when
\(A\) is a singleton or is connected and null. Chapman
triangulation and Z-set isotopy extension place \(A\) in an
end face of \(X\times[0,1]\). Small ambient isotopies track
successively finer chains in \(A\). A reparametrized flow
toward an anchor makes a dense open set of labels follow the
tracked point. The slow clock keeps the cluster set under
each fixed positive sampling interval, and relative measure
concentration gives the required full-measure set.

[Chapman, compact Hilbert cube manifold triangulation](https://doi.org/10.2140/pjm.1973.45.59)
[Anderson–Chapman, Theorem 6.1](https://doi.org/10.2140/pjm.1971.38.281)
[Complete proofs and Lean formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1216#issuecomment-7336097192)

### Relative concentration outside a closed fixed set

Let \(X\) be second-countable, locally compact and metrizable, and
let \(F\subset X\) be closed with Hilbert cube manifold complement.
For any specified countable families of Borel measures that are
sigma-finite on the complement and of relatively comeager
destinations, a residual set of homeomorphisms fixes \(F\) pointwise
and takes each measure into each destination up to relative outer
measure zero. The same result holds in the subgroup preserving
every complement component. For noncompact \(X\), the topology is
the uniform topology of maps and inverses on the one-point
compactification, with the point at infinity fixed.

Disjoint compact chart cores and supported cylinder compression
give density. The argument works on the compactification because
the supporting boxes lie in the open complement. Finite
restrictions of the measures and a countable intersection of
open dense conditions give the simultaneous statement.
For destinations with the Baire property, comeagerness is
necessary for residual concentration for every finite measure.
Evaluation at a point is an open map by supported point motion,
so a point mass detects any open set on which the exceptional
set is comeager.

[Complete proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1216#issuecomment-7336893596)

## Common omega-limits on finite metric graphs

The fourth bullet of §6.5 asks when a closed set is the
\(\omega\)-limit of almost every orbit. For a nondegenerate
finite connected metric graph with normalized edge length, a
nonempty closed \(A\) has this realization precisely when
\(A\) has length zero, is homeomorphic to the Cantor set, or
is a finite disjoint union of nondegenerate subcontinua.
On an interval, the last two alternatives are perfect nowhere
dense sets and finite disjoint unions of nondegenerate closed
intervals. The common limit set is the Milnor global attractor.
[Original question](https://arxiv.org/html/2611.15353v1#S6.SS5)

For a prescribed continuous \(g:A\to A\), an extension with
the common limit exists precisely when \((A,g)\) is internally
chain transitive and the internal points whose \(\omega_g\)
differs from \(A\) form a null set. To construct it, attach
an asymptotic pseudo-orbit as an actual orbit outside \(A\)
when no internal orbit has the desired limit. Include the
vertices in the resulting closed set \(B\). In each gap,
a plateau maps to a good orbit and short geodesic ramps join
the endpoint values. Summable reciprocal speeds give an
exponential estimate for entry into \(B\). The same ramps
pull null sets back to null sets, which excludes the bad
internal orbits.

For the classification, every compact zero-dimensional metric
space has a chain-transitive continuous selfmap. The argument
uses Akin–Rautio and joins the exceptional clopen
isolated-point closure to its Cantor complement using the
one-sided binary shift. At positive length, a nondegenerate
component forces almost every orbit in its interior to return
to it. Its finite component cycle must contain the whole
limit set. The finitely many nondegenerate components admit
full-branch affine edge maps whose Markov cylinders give
almost-sure recurrent visits to every open subarc. On a Cantor
space a minimal odometer gives the same conclusion.
[Akin–Rautio](https://doi.org/10.2140/pjm.2017.291.1)
· [Proofs and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1207)

## Prescribed common omega-limits in finite dimensions

Let \(X\) be a finite-dimensional compact convex set with Lebesgue
measure in its affine hull, or a closed connected smooth manifold
with smooth positive volume. Let \(A\subseteq X\) be nonempty
and closed, and let \(g\colon A\to A\) be continuous. There exists a
continuous extension \(f\colon X\to X\) with
\(\omega_f(x)=A\) for almost every \(x\) precisely when the
following conditions hold.

1. The restriction \(g\) admits a continuous extension to \(X\).
2. The system \((A,g)\) is internally chain transitive.
3. The set of \(a\in A\) with \(\omega_g(a)\ne A\) is null.

The first condition is automatic in the convex case by coordinatewise
Tietze extension followed by projection to \(X\). It is essential on
manifolds. On a torus, take a contractible circle and a disjoint
essential circle and interchange them by inverse homeomorphisms.
The swap is internally chain transitive, and the union is null.
An ambient extension would fill the essential loop by a disk.
The criterion addresses the common-limit requirement of the fourth
question in §6.5 with the additional prescription in the third
question. The geometric classification for freely chosen dynamics
on arbitrary compact metric spaces remains open.
[Original questions](https://arxiv.org/html/2611.15353v1#S6.SS5)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1210)

An orbit with omega-limit \(A\) gives internal chains by replacing
sufficiently late orbit segments by nearby points of \(A\). For
sufficiency, use a good internal orbit when one exists. Otherwise,
concatenate increasingly accurate finite chains visiting finer nets
of \(A\), and realize this sequence as an orbit of distinct points
outside the null set \(A\). In either case a closed invariant
\(B\supseteq A\) carries a dense forward-invariant set \(D\) of
good points. In the second case move the images of the attached
points using disjoint small neighborhoods. The displacements tend to
zero at \(A\), so the ambient extension remains continuous.

Triangulate the complement of \(B\) with mesh tending to zero at
\(B\). On each full simplex, map an inner simplex to a point
of \(D\). In a cone over a boundary face let \(s\) be the
source radius, let \(a\) be the inner radius and use the target
radius \(t\) given by
\[
t^n=\frac{s^n-a^n}{1-a^n}.
\]
The radial volume factor of the inverse is exactly \(1-a^n\).
In the convex case choose generic target vertices so that the
affine cone over every face has nonzero determinant. On a manifold,
compatible piecewise-linear charts give full-rank cones. A local
diffeomorphism fixing the boundary image can move a generic apex
to the prescribed point of \(D\). A second proof regularizes each
cone map by smooth approximation and first-jet transversality,
then uses boundary-fixed Oxtoby–Ulam transport to bound the
pushforward density. The resulting shell estimates sum to at most
\(q\) times the target volume for any chosen \(0<q<1\).
[Piecewise-linear proof and sources](https://github.com/the-omega-institute/trureturing-requests/issues/1210#issuecomment-7332728295)

For \(E\subseteq X\setminus B\), only the shells and null faces
can contribute to \(f^{-1}(E)\). This gives an exponential bound
\(q^k m(X\setminus B)\) for the set that has yet to enter \(B\)
after \(k\) steps. The shell bound also pulls null sets back to
null sets outside the plateaus. Since the bad set in \(B\) is
invariant under inverse images within \(B\) and misses \(D\),
its iterated preimages are null. For null \(A\), almost every
orbit enters through a plateau interior. The union of their
iterated preimages is open, conull and dense.

Consequently, for null \(A\) in these ambient spaces, occurrence
as the omega-limit of one orbit is equivalent to occurrence as
the common omega-limit almost everywhere. Every null continuum
is realizable with the identity restriction. In dimension at least
two, an arc disjoint from a closed topologist's sine curve gives
a perfect null set that cannot even be a single omega-limit.
An invariant chain-transitive set with finitely many components
requires a cyclic sequence of surjections between its components,
and an arc cannot surject continuously onto the non-locally-connected
sine curve. There are also realizations for arbitrary embedded
Cantor sets and for finite disjoint unions of full-dimensional
convex bodies in a convex ambient set.
[Consequences and constructions](https://github.com/the-omega-institute/trureturing-requests/issues/1210#issuecomment-7332728295)

### Singular and atomic reference measures

On a closed connected smooth manifold the same criterion holds
for every full-support Borel probability \(\mu\), including
singular and purely atomic measures. For a compact convex body
it holds for full-support probabilities giving its relative
boundary zero mass. The bad internal set must be
\(\mu\)-null, and a \(\mu\)-null target again has a good basin
containing an open conull subset.

The complement of the bad internal set is a dense
\(G_\delta\). Put a nonatomic full-support measure on it by
placing Cantor measures in each basic open set. Mix this measure
with the nonatomic part of \(\mu\) and use Oxtoby–Ulam to
carry the mixture to smooth volume. The volume theorem gives
a dense conull set of good points. A convergent composition
of small supported diffeomorphisms moves the remaining countable
atoms outside the target into this good set. The supports avoid
the target and previously moved atoms. Summable Lipschitz
distortions make the limit bi-Lipschitz, so it preserves the
volume measure class. Pull the resulting dynamics back by
the two homeomorphisms. For a null target, place the auxiliary
Cantor measures outside the target and use the open good
set from the volume construction.
[Boundary-fixed measure equivalence](https://arxiv.org/html/2302.01481#S2.Thmthm1)
· [Proof for arbitrary full-support measures](https://github.com/the-omega-institute/trureturing-requests/issues/1210#issuecomment-7332809993)
