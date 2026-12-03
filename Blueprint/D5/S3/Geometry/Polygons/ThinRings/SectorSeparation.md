# Erosion in the lower-left sector

## Abstract

Erosion in the lower-left sector.

Write W(n) for the hull width and L_n(y) for the rounded left endpoint. Folding an integer row j replaces it by min(j,W(n)−j). The sector starts at s(n)=corner(n)+⌊(n+1)/2⌋. For n≥7, s(n)≤y and 2y≤W(n), the corner test on a neighboring row j uses C_n(j)=max(L_n(j−n−1),L_n(j+n+1))+n+1. The separation estimates keep the right ring interval outside the relevant windows, ensure the erosion row is nonempty, and give the endpoint drift inequalities for the row count.

## Lean proof declarations

**Theorem 1.1 (sector_lowest_corner_nonnegative).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,7\,\leq\,n\,\Rightarrow\,0\,\leq\,\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,-\,2\,\cdot\,\mathrm{cast}\,n\,-\,1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.sector_lowest_corner_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.sector_lowest_corner_nonnegative`.

**Theorem 1.2 (maximum_erosion_candidates).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,-\,\mathrm{cast}\,n)\,=\,\mathrm{MehrdadFacets}.\mathrm{diagonalFloor}\,n\,+\,3\,\cdot\,\mathrm{cast}\,n\,+\,4\,\land\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n)\,=\,\mathrm{MehrdadFacets}.\mathrm{diagonalFloor}\,n\,+\,2\,\cdot\,\mathrm{cast}\,n\,+\,3\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.maximum_erosion_candidates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.maximum_erosion_candidates`.

**Theorem 1.3 (folded_row_bounds).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,j\,:\,\mathbb{Z}\},\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,j\,\Rightarrow\\j\,\leq\,y\,+\,\mathrm{cast}\,n\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j\,\land\\\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j\,\leq\,y\,+\,\mathrm{cast}\,n\,\land\,2\,\cdot\,\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.folded_row_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.folded_row_bounds`.

**Theorem 1.4 (neighboring_row_bounds).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,z\,:\,\mathbb{Z}\},\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,z\,\Rightarrow\\z\,\leq\,y\,+\,\mathrm{cast}\,n\,\Rightarrow\\2\,\cdot\,z\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,z\,\leq\\\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,y\,+\,\mathrm{cast}\,n\,+\,1\,\land\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,y\,\leq\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,z\,+\,\mathrm{cast}\,n\,+\,1\,\land\\\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,z\,+\,\mathrm{cast}\,n\,+\,1\,\leq\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,z\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.neighboring_row_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.neighboring_row_bounds`.

**Theorem 1.5 (erosion_antitone).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{s\,t\,:\,\mathbb{Z}\},\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,-\,\mathrm{cast}\,n\,\leq\,s\,\Rightarrow\\s\,\leq\,t\,\Rightarrow\,2\,\cdot\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,t\,\leq\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,s\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.erosion_antitone`.

**Theorem 1.6 (width_gap_int).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,7\,\leq\,n\,\Rightarrow\,2\,\cdot\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,+\,\mathrm{cast}\,n)\,+\,(9\,\cdot\,\mathrm{cast}\,n\,-\,4)\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.width_gap_int` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.width_gap_int`.

**Theorem 1.7 (erosion_midpoint_bound).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,j\,:\,\mathbb{Z}\},\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,j\,\Rightarrow\\j\,\leq\,y\,+\,\mathrm{cast}\,n\,\Rightarrow\\0\,\leq\,j\,-\,\mathrm{cast}\,n\,-\,1\,\land\\j\,+\,\mathrm{cast}\,n\,+\,1\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\land\\2\,\cdot\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j)\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_midpoint_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.erosion_midpoint_bound`.

**Theorem 1.8 (full_separation_threshold).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,(w\,:\,\mathbb{Z}),\\(\forall\,(y\,j\,:\,\mathbb{Z}),\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,j\,\Rightarrow\\j\,\leq\,y\,+\,\mathrm{cast}\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,y\,-\,1\,+\,\mathrm{cast}\,n\,+\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j)\,\leq\\w)\,\iff\\2\,\cdot\,\mathrm{MehrdadFacets}.\mathrm{diagonalFloor}\,n\,+\,6\,\cdot\,\mathrm{cast}\,n\,+\,6\,\leq\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.full_separation_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.full_separation_threshold`.

**Theorem 1.9 (full_separation).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,j\,:\,\mathbb{Z}\},\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\y\,-\,\mathrm{cast}\,n\,\leq\,j\,\Rightarrow\\j\,\leq\,y\,+\,\mathrm{cast}\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,y\,-\,1\,+\,\mathrm{cast}\,n\,+\,\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j)\,\leq\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.full_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.full_separation`.

**Theorem 1.10 (row_at_fold).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,(h\,y\,:\,\mathbb{Z}),\\0\,\leq\,y\,\Rightarrow\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,(\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,y)\,=\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.row_at_fold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_at_fold`.

**Theorem 1.11 (erosion_candidate_eq_corner_max).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{j\,:\,\mathbb{Z}\},\\0\,\leq\,j\,-\,\mathrm{cast}\,n\,-\,1\,\Rightarrow\\j\,+\,\mathrm{cast}\,n\,+\,1\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{erosionLeft}\,n\,(\mathrm{MehrdadFacets}.\mathrm{fold}\,n\,j)\,=\\\mathrm{max}\,(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,(j\,-\,\mathrm{cast}\,n\,-\,1))\\(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,(j\,+\,\mathrm{cast}\,n\,+\,1))\,+\\\mathrm{cast}\,n\,+\\1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_candidate_eq_corner_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.erosion_candidate_eq_corner_max`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_antitone`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_candidate_eq_corner_max`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.erosion_midpoint_bound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.folded_row_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.full_separation`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.full_separation_threshold`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.maximum_erosion_candidates`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.neighboring_row_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.row_at_fold`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.sector_lowest_corner_nonnegative`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.width_gap_int`
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
