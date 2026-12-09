---
bibkey: trureturing2026fourfoldcupbound
authors: Trureturing contributors
year: 2026
title: A twenty-three-vertex lower bound for nonzero rational fourfold cup products
doi: null
url: https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7537215513
claim: A finite simplicial complex with a nonzero product of four rational degree-one cohomology classes has at least twenty-three vertices.
strata_touched: []
license: citation-only
triage: anchor
---

# A twenty-three-vertex lower bound for nonzero rational fourfold cup products

This result strengthens the previously established twenty-two-vertex lower bound in [the Lee–Lim–Nevo topology dossier](../Topology/leelimnevo2026minimumtorus.md). It concerns general finite simplicial complexes and therefore also applies to complexes with the rational cohomology ring of the four-torus. The 31-vertex lower bound proposed for the full torus ring remains a separate open problem.

**Theorem.** If four degree-one classes in rational simplicial cohomology have nonzero cup product, the simplicial complex has at least twenty-three vertices.

[Complete proof and three independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7537215513) · [Independent finite certificate and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7537215595)

## Reduction

The previously established bound excludes at most twenty-one vertices. A hypothetical 22-vertex detector has a connected seven-label cut A containing a flat four-simplex, with restriction rank at most two. The complementary B has fifteen labels, retains all six doubles, and has at least two independent triples. The universal exclusion of three independent triples on fifteen labels forces the cut rank and complementary triple rank both to be two. Write V for the four-dimensional rational degree-one subspace, N for the two-dimensional restriction kernel on A, and P for its annihilator in V*. The original detecting four-cycle gives actual signed triple cycles z_n on B parametrized by n in N, whose triple evaluation forms are represented by n under the volume pairing.

The independently reviewed prerequisites are as follows.

- [Lower bound through twenty-one labels](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7420827734)
- [Low seven-cut](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7421221993) and [connected version](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7530022575)
- [Universal fifteen-label triple rank at most two](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7533592161)
- [Final fixed-plane shell](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7533972143) and [six-label kernel containment](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7534555237), whose nine-label carrier premise was approved [here](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7534542326)
- [The actual signed cap family](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7535046339)
- [Facet groups, active ridge exclusivity, and opposite-facet pivot](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7534625476) and [weighted cap audit](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7535197547)

## The pure eight-label obstruction

In the final branch, every ambient B5 is nonflat, every rank-one B5 has period line in P, every B6 kernel lies in N, every B7 has zero double products, and every B8 is V-injective.

Suppose a pure union D of actual B tetrahedra on at most eight labels detects a nonzero V-double product. It uses exactly eight labels. Every six-label subset contains a tetrahedron, since otherwise two labels hit all tetrahedra and their cone subcomplexes would cover D, killing all double products by relative cup vanishing. Also, for every actual tetrahedron T of D, its four-label complement R contains at most one actual triangle. Indeed complement restriction rank must be at least two, since its kernel annihilates the nonzero alternating evaluation form by the flatness of T. Two triangles on four labels would give first Betti number at most one.

If R has one triangle F, its fourth label r is dominated by a vertex a of T. To see this, purity supplies a tetrahedron F+a. Every tetrahedron containing r must have at least two labels of T, since a second triangle in R is forbidden. If such a tetrahedron omitted a, two of its T-labels together with r would form a second triangle in the complement of F+a, which already contains T minus a. Thus all tetrahedra containing r contain a. The simplicial retraction sending r to a is contiguous to the identity after inclusion, so deletion of r preserves the nonzero double product. This contradicts ambient seven-label double vanishing.

Otherwise R has no triangle. For each of the six T-pairs, its union with R contains a tetrahedron. Such a tetrahedron consists of that pair and two R-labels. Gauge T flat. Each T-pair consequently has at least two R-labels whose two actual T-spokes agree. Each R-label has at most three equal pairs among its actual T-spokes, as four equal spokes would make a flat five-set. Equality holds in the total incidence count of twelve. Every R-label thus has three equal spokes and one actual nonzero omitted spoke in P. For each T-pair exactly two R-labels have equal spokes, forcing the four omitted indices to be distinct. Normalize the three equal spokes of each R-label to zero. For every pair of exterior labels, the tetrahedron on the complementary old pair uses precisely them and its triangle equation makes their mutual period zero. All periods on the ambient eight-set now lie in P, contradicting full restriction rank.

This proves the pure eight-label obstruction analytically. The independent combinatorial proof in the replay archive uses only the following necessary conditions: all eight labels occur, every pair is avoided by a tetrahedron, a tetrahedron's complement has at most one triangle, and adjacent tetrahedra exclude the triangle on their two omitted apices and any common-face vertex.

## Pure cap localization and full seven-label rank

If some B7 has nonzero restriction kernel, choose a nonzero alpha in N exact on it, and n in N independent of alpha. Order the seven-set first, represent alpha by a cocycle zero on its edges, and cap z_n by alpha. The resulting two-cycle has evaluation n wedge alpha and is supported outside the seven-set. It lies in the pure union of the nonzero z_n tetrahedra wholly outside it. For an exposed triangle F, all nonzero z_n tetrahedral cofaces have their other vertex in the seven-set. Two such cofaces form a rank-one B5 with period line in P, so alpha is exact there. Their omitted pair is actual and has alpha period zero because it lies in the seven-set. The two apex-to-F alpha values therefore agree. All these exposed contributions cancel by the signed sum-zero boundary equation. The surviving double-detecting cycle contradicts the pure eight-label obstruction. Hence all B7 are V-injective.

## Final facet and ridge count

Fix a supported tetrahedron T and normalize all its exterior passive labels (those for which N is exact on T plus the label) so their T-spokes lie in P. The graph on passive labels whose pairs have zero quotient period modulo P, including absent edges, is a matching. Indeed two such pairs sharing a label would make the corresponding seven-set with T have rank at most three.

The four nonempty supported facet-apex groups of T are disjoint and consist of one or two passive labels each. Let d count doubled groups. Each apex needs an exterior link neighbor on each of the three old ridges incident to its facet. For doubled groups the other member is already its unique zero-quotient passive partner, and its nonzero full pair period precludes the required link edge. All six ridge incidences per doubled group require active neighbors. A singleton apex has at most one passive partner, and that partner can serve on at most one old ridge: serving two would force all three old facet spokes equal, with zero residual on the pair, creating a flat five-set. Thus each singleton group has at least two active-neighbor incidences.

The actual ridge exclusivity lemma says each active serves at most one old ridge, and the opposite-facet pivot says it serves only one of the two facet groups at that ridge. Each active can serve at most two doubled-group incidences or one singleton-group incidence. The number of distinct active labels required is therefore at least

$$
3d+2(4-d)=8+d.
$$

There are only eleven exterior labels, of which 4+d are already passive facet apices. The number of available actives is at most 7-d. The inequality 8+d > 7-d excludes every supported tetrahedron, contrary to the nonzero triple evaluations. The hypothetical 22-vertex detector does not exist.

The final-branch proof, complete dependency-chain audit, and independent exact certificate replays are published in the research request. Lean formalization is a subsequent task.

## The wheel obstruction at twenty-three vertices

The possibility of a twenty-three-vertex detector remains open. In its rank-two flat-five branch, the rank-five double-cup complement has eleven labels and a two-dimensional restriction kernel (N) on each detecting torus. The ten-defect graph (G594) is the pentagonal wheel with an isolated label. It is excluded by combining four paired families of proper eight-vertex carriers. [Reduction to four families](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7552419714)

Two proper torus graphs on a shared eight-label set have connected spanning intersection. Each graph omits four edges of the complete graph and has minimum degree four. These facts rule out both a disconnected partition with parts of size at least two and an isolated vertex. Along the path of paired families, a rim label omitted by the middle family is an exchanged endpoint of both neighboring families. It has at least four neighbors in their shared eight-label set in each graph, so the two neighbor sets intersect. The resulting common edge aligns the two primitives at the missing rim label, giving one gauge for (N) on the ten labels outside the isolate.

Eight-label injectivity and the necessary coface constraints in this gauge reduce the 155 rational face profiles to ten. Exact checks on these ten use the old graph-cycle equations and the rational period constraints of all selected torus faces and forced source triangles. Every profile fails. [Common gauge proof, independent audit, and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7553150284)

## The bridge period obstruction

For the ten-defect graph G726, a single bridge joins the two complete defect subgraphs on three and four labels. Its closed star is disjoint from the flat five-set. A cocycle in the given four-dimensional space can be made zero on both sets simultaneously. Capping the two original triple detectors in this gauge recovers all five double evaluations in the eleven-label complement after bridge deletion. The separator proof then applies if one triple direction transverse to the old class (n) transfers through the deletion. Consequently at most two ordinary bridge triangle boundaries can have nonzero periods. Three would leave at most one ordinary vertex in the link, whose first homology would vanish. [Bridge deletion and signed transfer](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7554503324)

Let (P) be the span of the periods of the ordinary three-edge loops through the bridge. If these periods all vanish, the degree-one classes on an ordered cap descend after identifying the bridge endpoints. Lifting a detecting torus from the quotient gives an eight-label restriction contradiction. When (P) is a line with nonzero restriction to (N), its annihilator still detects the double product and contains a nonzero class of (N). A common primitive for that class across six projected torus domains enables a scalar coface test. The exact replay excludes all 39 rational period profiles. A surviving G726 configuration therefore has a period line annihilating (N), or a two-dimensional period space. [Zero-period proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7554489898) · [Transverse-period proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7554597501)

The signed separator uses double rank at least five after bridge deletion. On the eleven-label complement, a class exact on eight labels has zero cup product with the restriction kernel on the complementary three labels. That kernel has dimension at least three, so wedging with the exact class would give at least two independent elements of the double-cup kernel. Rank at least five precludes this. The argument also applies after pruning edges with no triangular cofaces.

When the bridge link has exactly two ordinary vertices \(u,v\), their edge must have nonzero period in the common bridge-star gauge. A zero-period completion would fill all the common-port squares. Deleting \(uv\) must then reduce the rank of the original triple evaluation. If both triple directions survived, they would extend across a replacement \(uv\) of period zero, transfer through the completed bridge link, and supply the five double directions for the separator. The link of \(uv\) must retain rational first homology after completion on compatible pairs and must contain at least two vertices outside the flat five-set. [Proofs and independent audits](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7556031199)


### Five common ports are impossible

In the common bridge-star gauge, the retained port-pair covectors in a pure double-cycle carrier are differences of port potentials. For each selection of four common ports, these differences span at most three dimensions. A nonzero class therefore vanishes on the eight labels consisting of the four endpoints and those four ports.

Deleting the bridge and the ordinary edge leaves at least four double-evaluation directions when there are five common ports. The ordinary edge link in the eleven-label complement then has at most two vertices, so the corresponding relative homology in degree two has dimension at most one. At rank five, the eight-label vanishing already contradicts complementary cup vanishing. At rank four, the two-dimensional cup kernel forces the vanishing classes of all five selections to be proportional. In the same gauge this class vanishes on nine labels and wedges with the full four-space into the kernel, which would give kernel dimension at least three.

With four common ports, the two-edge deletion has double rank at most four. In rank four its eight-label vanishing class lies in the original detecting plane. The three remaining labels must carry an actual unfilled triangle boundary whose nonzero period annihilates that plane. The 23-vertex endpoint remains open. [Five-port exclusion, four-port constraints, and independent audits](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7557046163)

### A rank-four transfer and a signed source obstruction

A four-port configuration is impossible when the ordinary-edge link has exactly two exterior labels and the spokes to its flat-set labels take exactly two distinct covector values in the flat-set gauge. This applies to both distributions of the common ports across the bridge. The rank-four cup kernel selects a line transverse to the old defect class. Capping a detector in that direction forces its relative link class at the ordinary edge to vanish. The transferred detector then meets the signed separator after edge replacement. At double rank four, any class exact on eight labels determines the same line in the original detecting plane. If the ordinary labels together with the larger clique admit such a class, a filling extending all four cocycles would make the entire detecting plane exact there. The signed cap calculation then gives a second restriction contradiction using the exact class and the old period on the complementary three-label cycle. [Four-port transfer](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7557351229) · [Rank-four separator and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7558412457)

When exactly one ordinary bridge period is nonzero and annihilates the detecting plane, every transverse detector must have a nonzero entry in three signed cap rows supplied by four specified source tetrahedra. The ordinary cofaces of the two exceptional spokes are disjoint, so when those signed entries vanish the pure cap has at most one of the two spokes. The full double evaluation descends under endpoint identification and the lifted small carrier contradicts eight-label restriction injectivity. [Signed source condition, proof, and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7557584140)

### Spoke values at the ordinary-edge link

With four common ports and two exterior vertices in the ordinary-edge link, group the flat-set link labels by their spoke covector in the flat-set gauge. A surviving configuration requires at least three distinct groups that each meet both exterior vertices through actual link edges. The distinct covectors of these groups must be affinely dependent. After completing each group and each exterior neighbor simplex, link homology records signed group coefficients with sum zero. The rank-four cup kernel selects a transverse detector whose cap has zero weighted sum of the spoke covectors. Affine independence would transfer that detector through the two cuts. [Affine dependence proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7558622954)

The signed separator also applies at double rank three if the cup kernel is the exterior square of a three-plane containing the detecting plane and the old defect class has nonzero period on the ordinary labels together with the larger clique. In the four-port case with rank three after both cuts and one-dimensional nonzero flat-set spoke differences, the cap image determines that kernel. The period through two common ports and their bridge endpoint in the larger clique gives the required old period. The transverse triple functional must vanish on the ordinary-edge deletion in this case. [Rank-three separator and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7558901302)

### Complementary period constraints with two or three ports

Suppose the ordinary-edge link has two isolated exterior vertices and exactly two active flat-set spoke-value groups. Every original triple detector in the old defect direction has zero signed coordinate in the completed ordinary-edge link. At double rank four after the two cuts, the cup kernel has that old class as its common exterior factor, and the active spoke difference annihilates the detecting plane.

With three common ports, the four labels complementary to the four endpoints and the common ports must have all six edges and no triangular face. Their period rank is three, with restriction kernel the old defect line. With two common ports, the complementary five labels require faithful restriction of the entire four-dimensional space, hence first Betti number at least four. [Proof, independent review, and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7559815190)

Under these two-group and rank-four hypotheses, three common ports are impossible. For each of the two noncommon old labels, order the cap by the old defect class to avoid that label and the opposite bridge endpoint. Each cap retains the exterior evaluation of the detecting plane. On the complementary four-label graph, deleting the corresponding noncommon label leaves a three-cycle. Relative cup vanishing forces the period kernels of these two cycles to coincide, whereas the full period map of the triangle-free complete graph is injective and the two circuits are independent.

With two common ports under the same hypotheses, both ports must lie on the smaller side of the bridge. If any two noncommon, nonbridge labels lie on opposite sides, the old-class cap avoids both, leaving just three labels outside the endpoint and common-port block. The period restriction kernel on those three labels has dimension at least three. The endpoint and common-port block gives a surjection onto the quotient by the detecting plane, so relative cup vanishing forces that kernel into the detecting plane, a contradiction. [Ordered cap proofs and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7560083175)

Three common ports force double rank at most four after the cuts, for any size of the exterior ordinary-edge link and any number of active spoke groups. At rank five the cup kernel would be the exterior square of the detecting plane. The common-port potentials give a literal vanishing space of dimension at least two on the seven-label block. Its wedge with the restriction kernel on the other four labels cannot be confined to the exterior square of the detecting plane. It follows that the exterior ordinary-edge link is nonempty and disconnected. If it has exactly two vertices, the relative homology sequence forces double rank four. The two-active-group exclusion therefore applies directly in that case.

In the remaining two-port rank-four case with two active spoke groups, each deletion of a noncommon old label forces the period image on the other four complementary labels to contain the annihilator of the detecting plane. The intersection bounds for these graph cycle spaces force all ten edges on the five complementary labels. The resulting period equations allow at most one actual triangle. If both exterior ordinary-edge link labels lie in the larger clique, a nine-edge carrier containing the avoidance caps omits their pair. A ten-edge carrier must give that pair a coface at the larger-clique bridge endpoint and at the unique complementary triangle. [Proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7560965621)

The two-common-port branch with two isolated exterior ordinary-link vertices, two active groups and double rank four is impossible. An old pair of the larger clique with no complementary triangle has a forest as its link. Its signed tetrahedron coefficients vanish. If the old larger-clique triple is the only complementary triangle, the boundary equations produce the actual tetrahedra needed for a four-simplex boundary cancellation. The two triple detectors then avoid an old larger-clique pair. Deleting it preserves their five double cap evaluations and reduces the defect graph to G567, which the paired chart certificate excludes.

When either isolated exterior ordinary-link vertex is an old label, all active spoke covectors agree on the old defect class. The ordered cap argument and the same deletion proof exclude two common ports in this case for either double rank and any number of active groups. In the analogous three-port case with an old exterior link label, the surviving rank-four kernel must have a common factor transverse to the old class, and the active spoke values must admit a nonzero affine dependence. [Proofs, independent audits, and G567 replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7561570795)
