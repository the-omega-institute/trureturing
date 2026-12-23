# Certificates for radii one through four

## Abstract

Certificates for radii one through four.

For n=1,2,3,4, the respective widths are 3, 12, 33, 66 and the thresholds Q(n)=2n²+2n+1 are 5, 13, 25, 41. At each radius, every decoded interval pair on y=0 through w equals the pair obtained by clipping the outer and eroded halfplanes. The row checks give the corresponding threshold at every site of the finite shell.

## Lean proof declarations

**Theorem 1.1 (dirs1_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,1\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs1_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs1_eq`.

**Theorem 1.2 (gens1_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,1\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens1_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens1_eq`.

**Theorem 1.3 (facets1_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens1}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=3\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets1_0`.

**Theorem 1.4 (facets1_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens1}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=5\},\,\{a:=-1,\,b:=-1,\,c:=-1\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets1_1`.

**Theorem 1.5 (facets1_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens1}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=3\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets1_2`.

**Theorem 1.6 (facets1_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens1}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=2\},\,\{a:=1,\,b:=-1,\,c:=2\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets1_3`.

**Theorem 1.7 (facets1_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,1\,3\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets1_eq`.

**Theorem 1.8 (rows1_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,3\,\mathrm{MehrdadSixBases}.\mathrm{rows1}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,1\,3)\,1\,3\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows1_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows1_covered_0`.

**Theorem 1.9 (rows1_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,3\,\mathrm{MehrdadSixBases}.\mathrm{rows1}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,1\,3)\,1\,3\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows1_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows1_covered`.

**Theorem 1.10 (count1_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,1\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,3\,\mathrm{MehrdadSixBases}.\mathrm{rows1})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count1_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count1_covered_0`.

**Theorem 1.11 (count1_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,1\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,3\,\mathrm{MehrdadSixBases}.\mathrm{rows1})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count1_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count1_covered`.

**Theorem 1.12 (base1).**

$$\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,1\,3$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.base1`.

**Theorem 1.13 (dirs2_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,2\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs2_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs2_eq`.

**Theorem 1.14 (gens2_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,2\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens2_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens2_eq`.

**Theorem 1.15 (facets2_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=12\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_0`.

**Theorem 1.16 (facets2_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(1,\,-2)\,=\,[\{a:=2,\,b:=1,\,c:=31\},\,\{a:=-2,\,b:=-1,\,c:=-5\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_1`.

**Theorem 1.17 (facets2_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=20\},\,\{a:=-1,\,b:=-1,\,c:=-4\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_2`.

**Theorem 1.18 (facets2_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=12\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_3`.

**Theorem 1.19 (facets2_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=8\},\,\{a:=1,\,b:=-1,\,c:=8\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_4`.

**Theorem 1.20 (facets2_5).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(1,\,2)\,=\,[\{a:=-2,\,b:=1,\,c:=7\},\,\{a:=2,\,b:=-1,\,c:=19\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_5`.

**Theorem 1.21 (facets2_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(2,\,-1)\,=\,[\{a:=1,\,b:=2,\,c:=31\},\,\{a:=-1,\,b:=-2,\,c:=-5\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_6`.

**Theorem 1.22 (facets2_7).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens2}\,(2,\,1)\,=\,[\{a:=-1,\,b:=2,\,c:=19\},\,\{a:=1,\,b:=-2,\,c:=7\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_7`.

**Theorem 1.23 (facets2_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets2_eq`.

**Theorem 1.24 (rows2_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12)\,2\,12\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows2_covered_0`.

**Theorem 1.25 (rows2_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12)\,2\,12\,\mathrm{cast}\,j)\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows2_covered_4`.

**Theorem 1.26 (rows2_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12)\,2\,12\,\mathrm{cast}\,j)\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows2_covered_8`.

**Theorem 1.27 (rows2_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12)\,2\,12\,\mathrm{cast}\,j)\,12\,13$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows2_covered_12`.

**Theorem 1.28 (rows2_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,2\,12)\,2\,12\,\mathrm{cast}\,j)\,0\,13$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows2_covered`.

**Theorem 1.29 (count2_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,2\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count2_covered_0`.

**Theorem 1.30 (count2_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,2\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count2_covered_4`.

**Theorem 1.31 (count2_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,2\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count2_covered_8`.

**Theorem 1.32 (count2_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,2\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,12\,13$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count2_covered_12`.

**Theorem 1.33 (count2_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,2\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,12\,\mathrm{MehrdadSixBases}.\mathrm{rows2})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,13$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count2_covered`.

**Theorem 1.34 (base2).**

$$\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,2\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.base2`.

**Theorem 1.35 (dirs3_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,3\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs3_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs3_eq`.

**Theorem 1.36 (gens3_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,3\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens3_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens3_eq`.

**Theorem 1.37 (facets3_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=33\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_0`.

**Theorem 1.38 (facets3_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,-3)\,=\,[\{a:=3,\,b:=1,\,c:=117\},\,\{a:=-3,\,b:=-1,\,c:=-15\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_1`.

**Theorem 1.39 (facets3_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,-2)\,=\,[\{a:=2,\,b:=1,\,c:=85\},\,\{a:=-2,\,b:=-1,\,c:=-14\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_2`.

**Theorem 1.40 (facets3_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=55\},\,\{a:=-1,\,b:=-1,\,c:=-11\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_3`.

**Theorem 1.41 (facets3_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=33\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_4`.

**Theorem 1.42 (facets3_5).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=22\},\,\{a:=1,\,b:=-1,\,c:=22\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_5`.

**Theorem 1.43 (facets3_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,2)\,=\,[\{a:=-2,\,b:=1,\,c:=19\},\,\{a:=2,\,b:=-1,\,c:=52\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_6`.

**Theorem 1.44 (facets3_7).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(1,\,3)\,=\,[\{a:=-3,\,b:=1,\,c:=18\},\,\{a:=3,\,b:=-1,\,c:=84\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_7`.

**Theorem 1.45 (facets3_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(2,\,-3)\,=\,[\{a:=3,\,b:=2,\,c:=139\},\,\{a:=-3,\,b:=-2,\,c:=-26\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_8`.

**Theorem 1.46 (facets3_9).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(2,\,-1)\,=\,[\{a:=1,\,b:=2,\,c:=85\},\,\{a:=-1,\,b:=-2,\,c:=-14\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_9` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_9`.

**Theorem 1.47 (facets3_10).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(2,\,1)\,=\,[\{a:=-1,\,b:=2,\,c:=52\},\,\{a:=1,\,b:=-2,\,c:=19\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_10` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_10`.

**Theorem 1.48 (facets3_11).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(2,\,3)\,=\,[\{a:=-3,\,b:=2,\,c:=40\},\,\{a:=3,\,b:=-2,\,c:=73\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_11` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_11`.

**Theorem 1.49 (facets3_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(3,\,-2)\,=\,[\{a:=2,\,b:=3,\,c:=139\},\,\{a:=-2,\,b:=-3,\,c:=-26\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_12`.

**Theorem 1.50 (facets3_13).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(3,\,-1)\,=\,[\{a:=1,\,b:=3,\,c:=117\},\,\{a:=-1,\,b:=-3,\,c:=-15\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_13` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_13`.

**Theorem 1.51 (facets3_14).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(3,\,1)\,=\,[\{a:=-1,\,b:=3,\,c:=84\},\,\{a:=1,\,b:=-3,\,c:=18\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_14` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_14`.

**Theorem 1.52 (facets3_15).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens3}\,(3,\,2)\,=\,[\{a:=-2,\,b:=3,\,c:=73\},\,\{a:=2,\,b:=-3,\,c:=40\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_15`.

**Theorem 1.53 (facets3_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets3_eq`.

**Theorem 1.54 (rows3_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_0`.

**Theorem 1.55 (rows3_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_4`.

**Theorem 1.56 (rows3_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_8`.

**Theorem 1.57 (rows3_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_12`.

**Theorem 1.58 (rows3_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_16`.

**Theorem 1.59 (rows3_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_20`.

**Theorem 1.60 (rows3_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_24`.

**Theorem 1.61 (rows3_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_28`.

**Theorem 1.62 (rows3_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,32\,34$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered_32`.

**Theorem 1.63 (rows3_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,3\,33)\,3\,33\,\mathrm{cast}\,j)\,0\,34$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows3_covered`.

**Theorem 1.64 (count3_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_0`.

**Theorem 1.65 (count3_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_4`.

**Theorem 1.66 (count3_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_8`.

**Theorem 1.67 (count3_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_12`.

**Theorem 1.68 (count3_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_16`.

**Theorem 1.69 (count3_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_20`.

**Theorem 1.70 (count3_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_24`.

**Theorem 1.71 (count3_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_28`.

**Theorem 1.72 (count3_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,32\,34$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered_32`.

**Theorem 1.73 (count3_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,3\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,33\,\mathrm{MehrdadSixBases}.\mathrm{rows3})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,34$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count3_covered`.

**Theorem 1.74 (base3).**

$$\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,3\,33$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.base3`.

**Theorem 1.75 (dirs4_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,4\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs4_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs4_eq`.

**Theorem 1.76 (gens4_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,4\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens4_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens4_eq`.

**Theorem 1.77 (facets4_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=66\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_0`.

**Theorem 1.78 (facets4_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,-4)\,=\,[\{a:=4,\,b:=1,\,c:=299\},\,\{a:=-4,\,b:=-1,\,c:=-31\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_1`.

**Theorem 1.79 (facets4_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,-3)\,=\,[\{a:=3,\,b:=1,\,c:=234\},\,\{a:=-3,\,b:=-1,\,c:=-30\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_2`.

**Theorem 1.80 (facets4_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,-2)\,=\,[\{a:=2,\,b:=1,\,c:=170\},\,\{a:=-2,\,b:=-1,\,c:=-28\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_3`.

**Theorem 1.81 (facets4_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=110\},\,\{a:=-1,\,b:=-1,\,c:=-22\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_4`.

**Theorem 1.82 (facets4_5).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=66\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_5`.

**Theorem 1.83 (facets4_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=44\},\,\{a:=1,\,b:=-1,\,c:=44\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_6`.

**Theorem 1.84 (facets4_7).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,2)\,=\,[\{a:=-2,\,b:=1,\,c:=38\},\,\{a:=2,\,b:=-1,\,c:=104\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_7`.

**Theorem 1.85 (facets4_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,3)\,=\,[\{a:=-3,\,b:=1,\,c:=36\},\,\{a:=3,\,b:=-1,\,c:=168\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_8`.

**Theorem 1.86 (facets4_9).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(1,\,4)\,=\,[\{a:=-4,\,b:=1,\,c:=35\},\,\{a:=4,\,b:=-1,\,c:=233\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_9` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_9`.

**Theorem 1.87 (facets4_10).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(2,\,-3)\,=\,[\{a:=3,\,b:=2,\,c:=278\},\,\{a:=-3,\,b:=-2,\,c:=-52\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_10` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_10`.

**Theorem 1.88 (facets4_11).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(2,\,-1)\,=\,[\{a:=1,\,b:=2,\,c:=170\},\,\{a:=-1,\,b:=-2,\,c:=-28\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_11` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_11`.

**Theorem 1.89 (facets4_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(2,\,1)\,=\,[\{a:=-1,\,b:=2,\,c:=104\},\,\{a:=1,\,b:=-2,\,c:=38\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_12`.

**Theorem 1.90 (facets4_13).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(2,\,3)\,=\,[\{a:=-3,\,b:=2,\,c:=80\},\,\{a:=3,\,b:=-2,\,c:=146\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_13` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_13`.

**Theorem 1.91 (facets4_14).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,-4)\,=\,[\{a:=4,\,b:=3,\,c:=387\},\,\{a:=-4,\,b:=-3,\,c:=-75\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_14` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_14`.

**Theorem 1.92 (facets4_15).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,-2)\,=\,[\{a:=2,\,b:=3,\,c:=278\},\,\{a:=-2,\,b:=-3,\,c:=-52\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_15`.

**Theorem 1.93 (facets4_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,-1)\,=\,[\{a:=1,\,b:=3,\,c:=234\},\,\{a:=-1,\,b:=-3,\,c:=-30\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_16`.

**Theorem 1.94 (facets4_17).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,1)\,=\,[\{a:=-1,\,b:=3,\,c:=168\},\,\{a:=1,\,b:=-3,\,c:=36\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_17`.

**Theorem 1.95 (facets4_18).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,2)\,=\,[\{a:=-2,\,b:=3,\,c:=146\},\,\{a:=2,\,b:=-3,\,c:=80\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_18` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_18`.

**Theorem 1.96 (facets4_19).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(3,\,4)\,=\,[\{a:=-4,\,b:=3,\,c:=123\},\,\{a:=4,\,b:=-3,\,c:=189\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_19` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_19`.

**Theorem 1.97 (facets4_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(4,\,-3)\,=\,[\{a:=3,\,b:=4,\,c:=387\},\,\{a:=-3,\,b:=-4,\,c:=-75\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_20`.

**Theorem 1.98 (facets4_21).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(4,\,-1)\,=\,[\{a:=1,\,b:=4,\,c:=299\},\,\{a:=-1,\,b:=-4,\,c:=-31\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_21` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_21`.

**Theorem 1.99 (facets4_22).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(4,\,1)\,=\,[\{a:=-1,\,b:=4,\,c:=233\},\,\{a:=1,\,b:=-4,\,c:=35\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_22` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_22`.

**Theorem 1.100 (facets4_23).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens4}\,(4,\,3)\,=\,[\{a:=-3,\,b:=4,\,c:=189\},\,\{a:=3,\,b:=-4,\,c:=123\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_23`.

**Theorem 1.101 (facets4_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets4_eq`.

**Theorem 1.102 (rows4_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_0`.

**Theorem 1.103 (rows4_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_4`.

**Theorem 1.104 (rows4_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_8`.

**Theorem 1.105 (rows4_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_12`.

**Theorem 1.106 (rows4_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_16`.

**Theorem 1.107 (rows4_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_20`.

**Theorem 1.108 (rows4_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_24`.

**Theorem 1.109 (rows4_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_28`.

**Theorem 1.110 (rows4_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,32\,36$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_32`.

**Theorem 1.111 (rows4_covered_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,36\,40$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_36`.

**Theorem 1.112 (rows4_covered_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,40\,44$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_40`.

**Theorem 1.113 (rows4_covered_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,44\,48$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_44`.

**Theorem 1.114 (rows4_covered_48).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,48\,52$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_48`.

**Theorem 1.115 (rows4_covered_52).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,52\,56$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_52` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_52`.

**Theorem 1.116 (rows4_covered_56).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,56\,60$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_56` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_56`.

**Theorem 1.117 (rows4_covered_60).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,60\,64$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_60` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_60`.

**Theorem 1.118 (rows4_covered_64).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,64\,67$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered_64`.

**Theorem 1.119 (rows4_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,4\,66)\,4\,66\,\mathrm{cast}\,j)\,0\,67$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows4_covered`.

**Theorem 1.120 (count4_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_0`.

**Theorem 1.121 (count4_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_4`.

**Theorem 1.122 (count4_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_8`.

**Theorem 1.123 (count4_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_12`.

**Theorem 1.124 (count4_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_16`.

**Theorem 1.125 (count4_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_20`.

**Theorem 1.126 (count4_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_24`.

**Theorem 1.127 (count4_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_28`.

**Theorem 1.128 (count4_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,32\,36$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_32`.

**Theorem 1.129 (count4_covered_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,36\,40$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_36`.

**Theorem 1.130 (count4_covered_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,40\,44$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_40`.

**Theorem 1.131 (count4_covered_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,44\,48$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_44`.

**Theorem 1.132 (count4_covered_48).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,48\,52$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_48`.

**Theorem 1.133 (count4_covered_52).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,52\,56$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_52` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_52`.

**Theorem 1.134 (count4_covered_56).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,56\,60$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_56` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_56`.

**Theorem 1.135 (count4_covered_60).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,60\,64$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_60` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_60`.

**Theorem 1.136 (count4_covered_64).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,64\,67$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered_64`.

**Theorem 1.137 (count4_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,4\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,66\,\mathrm{MehrdadSixBases}.\mathrm{rows4})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,67$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count4_covered`.

**Theorem 1.138 (base4).**

$$\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,4\,66$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.base4`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.base4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count1_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count1_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count2_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count3_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_48`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_52`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_56`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_60`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_64`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.count4_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs1_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs2_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs3_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.dirs4_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets1_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_7`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets2_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_10`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_11`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_13`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_14`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_15`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_7`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_9`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets3_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_10`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_11`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_13`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_14`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_15`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_17`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_18`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_19`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_21`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_22`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_23`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_7`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_9`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.facets4_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens1_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens2_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens3_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.gens4_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows1_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows1_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows2_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows3_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_48`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_52`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_56`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_60`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_64`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.rows4_covered_8`
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker](RowChecker.md)
