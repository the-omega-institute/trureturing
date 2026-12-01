# Transfer from exact halfplanes at small radii

## Abstract

Transfer from exact halfplanes at small radii.

For 1≤n≤6, an embedded lattice point belongs to the normalized zonotope exactly when it satisfies the finite certificate’s halfplanes. The construction matches the primitive generators, translation and integer support in every selected direction. The active left edge on each row and its reflected support bound the point from both sides. Convexity then gives the reverse membership implication.

**Theorem 1.1 (Closed ring-neighborhood lower bound for radii one through six).**

$$\forall n \in \mathbb{N},\; ((1 \leq n) \implies ((n \leq 6) \implies \forall p \in (\mathbb{Z} \times \mathbb{Z}),\; ((p \in \operatorname{R}\left(n\right)) \implies (2n^{2}+2n+1 \leq \operatorname{N}\left(n, p\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lattice hull equivalence identifies both square windows and erosion shells. The finite certificate supplies a duplicate-free neighbor list whose membership agrees exactly with the original filtered finset. Its length equals the original closed count. Here R(n) denotes the original ring, N(n,p) its closed count and Q(n)=2n²+2n+1.

## Lean proof declarations

**Theorem 1.2 (directions_list_nodup).**

$$\forall\,(n\,:\,\mathbb{N}),\,(\mathrm{MehrdadSixBases}.\mathrm{directions}\,n).\mathrm{Nodup}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.directions_list_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.directions_list_nodup`.

**Theorem 1.3 (list_directions_toFinset).**

$$\forall\,(n\,:\,\mathbb{N}),\,(\mathrm{MehrdadSixBases}.\mathrm{directions}\,n).\mathrm{toFinset}\,=\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.list_directions_toFinset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.list_directions_toFinset`.

**Theorem 1.4 (list_sum_directions).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(f\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathbb{Z}),\\(\mathrm{List}.\mathrm{map}\,f\,(\mathrm{MehrdadSixBases}.\mathrm{directions}\,n)).\mathrm{sum}\,=\,\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,f\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.list_sum_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.list_sum_directions`.

**Theorem 1.5 (generator_eq).**

$$\forall\,(n\,:\,\mathbb{N})\,(d\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadSixBases}.\mathrm{generator}\,n\,d\,=\,\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d\,\cdot\,d$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.generator_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.generator_eq`.

**Theorem 1.6 (translation_eq).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadSixBases}.\mathrm{translation}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,=\,\mathrm{MehrdadThinRing}.\mathrm{origin}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.translation_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.translation_eq`.

**Theorem 1.7 (finite_support_eq).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,u\,=\,\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.finite_support_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.finite_support_eq`.

**Theorem 1.8 (holds_support_iff).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(p\,u\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadSixBases}.\mathrm{Halfplane}.\mathrm{Holds}\\\{\,a\,:=\,u.1,\,b\,:=\,u.2,\,c\,:=\,\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,u\,\}\,p\,\iff\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,p)\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,u)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.holds_support_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.holds_support_iff`.

**Theorem 1.9 (normals_in_facets).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadAllRadii}.P\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\\mathrm{have}\,u\,:=\,(-d.2,\,d.1);\\\mathrm{have}\,f\,:=\,\mathrm{fun}\,v\,=>\,\{\,a\,:=\,v.1,\,b\,:=\,v.2,\,c\,:=\,\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,v\,\};\\f\,u\,\in\,\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w\,\land\,f\,(-u)\,\in\,\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.normals_in_facets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.normals_in_facets`.

**Theorem 1.10 (hull_height_match).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,n\,\leq\,6\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{width}\,n\,=\,\mathrm{MehrdadSixBases}.\mathrm{width}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.hull_height_match` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.hull_height_match`.

**Theorem 1.11 (facet_upward).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\mathrm{have}\,u\,:=\,(-\mathrm{cast}\,d.2,\,d.1);\\\mathrm{have}\,f\,:=\,\mathrm{fun}\,v\,=>\,\{\,a\,:=\,v.1,\,b\,:=\,v.2,\,c\,:=\,\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,v\,\};\\f\,u\,\in\,\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w\,\land\,f\,(-u)\,\in\,\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.facet_upward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.facet_upward`.

**Theorem 1.12 (facet_reflected).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\mathrm{have}\,v\,:=\,(\mathrm{cast}\,d.2,\,d.1);\\\{\,a\,:=\,v.1,\,b\,:=\,v.2,\,c\,:=\,\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,v\,\}\,\in\,\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.facet_reflected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.facet_reflected`.

**Theorem 1.13 (walk_right_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{MehrdadZonotopeRows}.\mathrm{throughHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,\Rightarrow\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,(\mathrm{cast}\,d.2,\,d.1)\\(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,\mathrm{MehrdadZonotopeRows}.\mathrm{walkLine}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,y,\,y)\,=\\\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,(\mathrm{cast}\,d.2,\,d.1))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.walk_right_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.walk_right_support`.

**Theorem 1.14 (finite_facets_match).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\n\,\leq\,6\,\Rightarrow\\\forall\,(p\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\\\mathrm{MehrdadSixBases}.\mathrm{Poly}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,(\mathrm{MehrdadSixBases}.\mathrm{width}\,n))\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.finite_facets_match` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.finite_facets_match`.

**Theorem 1.15 (box_match).**

$$\forall\,(n\,:\,\mathbb{N})\,(p\,q\,:\,\mathrm{MehrdadAllRadii}.P),\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,p\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{InBox}\,n\,p\,q$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.box_match` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.box_match`.

**Theorem 1.16 (shell_match).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadAllRadii}.P),\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\iff\\\mathrm{MehrdadSixBases}.\mathrm{LatticeShell}\,(\mathrm{fun}\,q\,=>\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.shell_match` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.shell_match`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.box_match`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.directions_list_nodup`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.facet_reflected`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.facet_upward`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.finite_facets_match`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.finite_support_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.generator_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.holds_support_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.hull_height_match`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.list_directions_toFinset`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.list_sum_directions`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.normals_in_facets`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.shell_match`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.translation_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SmallRadii.walk_right_support`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk](BoundaryWalk.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate](Finite/Certificate.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker](Finite/RowChecker.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints](LeftEndpoints.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/VertexCounts](VertexCounts.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows](ZonotopeRows.md)
