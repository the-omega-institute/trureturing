# The exact finite shell certificate

## Abstract

The exact finite shell certificate.

For radii n=1,2,3,4,5,6, the normalized axis widths W(n) are 3,12,33,66,129,192. In the corresponding integer halfplane systems the supports in the negative coordinate directions are zero, and the supports in the positive coordinate directions equal W(n).

**Theorem 1.1 (The certified count transports through exact lattice membership).**

$$\forall n \in \mathbb{N},\; ((1 \leq n) \implies ((n \leq 6) \implies \forall K \in ((\mathbb{Z} \times \mathbb{Z}) \Rightarrow Prop),\; ((\forall q \in (\mathbb{Z} \times \mathbb{Z}),\; (\operatorname{K}\left(q\right) \iff \operatorname{Poly}\left(\operatorname{facets}\left(n, \operatorname{W}\left(n\right)\right), q\right))) \implies \forall p \in (\mathbb{Z} \times \mathbb{Z}),\; (\operatorname{LatticeShell}\left(K, n, p\right) \implies \exists L \in \operatorname{List}\left((\mathbb{Z} \times \mathbb{Z})\right),\; (\operatorname{Nodup}\left(L\right) \land ((\operatorname{Q}\left(n\right) \leq \operatorname{length}\left(L\right)) \land \forall q \in (\mathbb{Z} \times \mathbb{Z}),\; ((q \in L) \iff (\operatorname{InBox}\left(n, p, q\right) \land \operatorname{LatticeShell}\left(K, n, q\right)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any lattice membership predicate K agreeing pointwise with the selected halfplanes, the theorem returns an exact duplicate-free list of the radius-n neighbors in the erosion shell of K. Its length is at least Q(n)=2n²+2n+1. K has no convexity premise. The shell uses erosion by the radius-(n+1) box.

## Lean proof declarations

**Theorem 1.2 (six_bases).**

$$\forall\,(n\,:\,\mathbb{N}),\,1\,\leq\,n\,\Rightarrow\,n\,\leq\,6\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,n\,(\mathrm{MehrdadSixBases}.\mathrm{width}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.six_bases`.

**Theorem 1.3 (axis_support_six).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\1\,\leq\,n\,\Rightarrow\\n\,\leq\,6\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,(-1,\,0)\,=\,0\,\land\\\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,(0,\,-1)\,=\,0\,\land\\\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,(1,\,0)\,=\,\mathrm{cast}\,(\mathrm{MehrdadSixBases}.\mathrm{width}\,n)\,\land\\\mathrm{MehrdadSixBases}.\mathrm{support}\,(\mathrm{MehrdadSixBases}.\mathrm{generators}\,n)\,(0,\,1)\,=\,\mathrm{cast}\,(\mathrm{MehrdadSixBases}.\mathrm{width}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.axis_support_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.axis_support_six`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.axis_support_six`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull`
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour](RadiiOneToFour.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive](RadiusFive.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSix](RadiusSix.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows](RadiusSixRows.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker](RowChecker.md)
