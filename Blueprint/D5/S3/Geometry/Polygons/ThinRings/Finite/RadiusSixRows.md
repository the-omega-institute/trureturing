# Exact intervals at radius six

## Abstract

Exact intervals at radius six.

At n=6 and width 192, all 193 decoded row pairs agree with halfplane clipping at erosion radii zero and seven. The signed endpoint at row j in each packed column is ⌊column/1024ʲ⌋ mod 1024−512, with an empty row outside the inclusive index range.

## Lean proof declarations

**Theorem 1.1 (dirs6_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,6\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs6}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.dirs6_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs6_eq`.

**Theorem 1.2 (gens6_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,6\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens6}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.gens6_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens6_eq`.

**Theorem 1.3 (facets6_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=192\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_0`.

**Theorem 1.4 (facets6_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-6)\,=\,[\{a:=6,\,b:=1,\,c:=1251\},\,\{a:=-6,\,b:=-1,\,c:=-93\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_1`.

**Theorem 1.5 (facets6_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-5)\,=\,[\{a:=5,\,b:=1,\,c:=1060\},\,\{a:=-5,\,b:=-1,\,c:=-92\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_2`.

**Theorem 1.6 (facets6_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-4)\,=\,[\{a:=4,\,b:=1,\,c:=870\},\,\{a:=-4,\,b:=-1,\,c:=-90\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_3`.

**Theorem 1.7 (facets6_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-3)\,=\,[\{a:=3,\,b:=1,\,c:=681\},\,\{a:=-3,\,b:=-1,\,c:=-87\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_4`.

**Theorem 1.8 (facets6_5).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-2)\,=\,[\{a:=2,\,b:=1,\,c:=495\},\,\{a:=-2,\,b:=-1,\,c:=-81\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_5`.

**Theorem 1.9 (facets6_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=320\},\,\{a:=-1,\,b:=-1,\,c:=-64\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_6`.

**Theorem 1.10 (facets6_7).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=192\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_7`.

**Theorem 1.11 (facets6_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=128\},\,\{a:=1,\,b:=-1,\,c:=128\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_8`.

**Theorem 1.12 (facets6_9).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,2)\,=\,[\{a:=-2,\,b:=1,\,c:=111\},\,\{a:=2,\,b:=-1,\,c:=303\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_9` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_9`.

**Theorem 1.13 (facets6_10).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,3)\,=\,[\{a:=-3,\,b:=1,\,c:=105\},\,\{a:=3,\,b:=-1,\,c:=489\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_10` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_10`.

**Theorem 1.14 (facets6_11).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,4)\,=\,[\{a:=-4,\,b:=1,\,c:=102\},\,\{a:=4,\,b:=-1,\,c:=678\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_11` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_11`.

**Theorem 1.15 (facets6_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,5)\,=\,[\{a:=-5,\,b:=1,\,c:=100\},\,\{a:=5,\,b:=-1,\,c:=868\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_12`.

**Theorem 1.16 (facets6_13).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(1,\,6)\,=\,[\{a:=-6,\,b:=1,\,c:=99\},\,\{a:=6,\,b:=-1,\,c:=1059\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_13` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_13`.

**Theorem 1.17 (facets6_14).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,-5)\,=\,[\{a:=5,\,b:=2,\,c:=1175\},\,\{a:=-5,\,b:=-2,\,c:=-169\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_14` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_14`.

**Theorem 1.18 (facets6_15).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,-3)\,=\,[\{a:=3,\,b:=2,\,c:=809\},\,\{a:=-3,\,b:=-2,\,c:=-151\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_15`.

**Theorem 1.19 (facets6_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,-1)\,=\,[\{a:=1,\,b:=2,\,c:=495\},\,\{a:=-1,\,b:=-2,\,c:=-81\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_16`.

**Theorem 1.20 (facets6_17).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,1)\,=\,[\{a:=-1,\,b:=2,\,c:=303\},\,\{a:=1,\,b:=-2,\,c:=111\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_17`.

**Theorem 1.21 (facets6_18).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,3)\,=\,[\{a:=-3,\,b:=2,\,c:=233\},\,\{a:=3,\,b:=-2,\,c:=425\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_18` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_18`.

**Theorem 1.22 (facets6_19).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(2,\,5)\,=\,[\{a:=-5,\,b:=2,\,c:=215\},\,\{a:=5,\,b:=-2,\,c:=791\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_19` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_19`.

**Theorem 1.23 (facets6_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,-5)\,=\,[\{a:=5,\,b:=3,\,c:=1303\},\,\{a:=-5,\,b:=-3,\,c:=-233\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_20`.

**Theorem 1.24 (facets6_21).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,-4)\,=\,[\{a:=4,\,b:=3,\,c:=1126\},\,\{a:=-4,\,b:=-3,\,c:=-218\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_21` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_21`.

**Theorem 1.25 (facets6_22).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,-2)\,=\,[\{a:=2,\,b:=3,\,c:=809\},\,\{a:=-2,\,b:=-3,\,c:=-151\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_22` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_22`.

**Theorem 1.26 (facets6_23).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,-1)\,=\,[\{a:=1,\,b:=3,\,c:=681\},\,\{a:=-1,\,b:=-3,\,c:=-87\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_23`.

**Theorem 1.27 (facets6_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,1)\,=\,[\{a:=-1,\,b:=3,\,c:=489\},\,\{a:=1,\,b:=-3,\,c:=105\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_24`.

**Theorem 1.28 (facets6_25).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,2)\,=\,[\{a:=-2,\,b:=3,\,c:=425\},\,\{a:=2,\,b:=-3,\,c:=233\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_25`.

**Theorem 1.29 (facets6_26).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,4)\,=\,[\{a:=-4,\,b:=3,\,c:=358\},\,\{a:=4,\,b:=-3,\,c:=550\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_26` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_26`.

**Theorem 1.30 (facets6_27).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(3,\,5)\,=\,[\{a:=-5,\,b:=3,\,c:=343\},\,\{a:=5,\,b:=-3,\,c:=727\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_27` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_27`.

**Theorem 1.31 (facets6_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,-5)\,=\,[\{a:=5,\,b:=4,\,c:=1444\},\,\{a:=-5,\,b:=-4,\,c:=-284\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_28`.

**Theorem 1.32 (facets6_29).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,-3)\,=\,[\{a:=3,\,b:=4,\,c:=1126\},\,\{a:=-3,\,b:=-4,\,c:=-218\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_29` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_29`.

**Theorem 1.33 (facets6_30).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,-1)\,=\,[\{a:=1,\,b:=4,\,c:=870\},\,\{a:=-1,\,b:=-4,\,c:=-90\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_30` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_30`.

**Theorem 1.34 (facets6_31).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,1)\,=\,[\{a:=-1,\,b:=4,\,c:=678\},\,\{a:=1,\,b:=-4,\,c:=102\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_31` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_31`.

**Theorem 1.35 (facets6_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,3)\,=\,[\{a:=-3,\,b:=4,\,c:=550\},\,\{a:=3,\,b:=-4,\,c:=358\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_32`.

**Theorem 1.36 (facets6_33).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(4,\,5)\,=\,[\{a:=-5,\,b:=4,\,c:=484\},\,\{a:=5,\,b:=-4,\,c:=676\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_33` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_33`.

**Theorem 1.37 (facets6_34).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,-6)\,=\,[\{a:=6,\,b:=5,\,c:=1763\},\,\{a:=-6,\,b:=-5,\,c:=-349\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_34`.

**Theorem 1.38 (facets6_35).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,-4)\,=\,[\{a:=4,\,b:=5,\,c:=1444\},\,\{a:=-4,\,b:=-5,\,c:=-284\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_35` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_35`.

**Theorem 1.39 (facets6_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,-3)\,=\,[\{a:=3,\,b:=5,\,c:=1303\},\,\{a:=-3,\,b:=-5,\,c:=-233\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_36`.

**Theorem 1.40 (facets6_37).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,-2)\,=\,[\{a:=2,\,b:=5,\,c:=1175\},\,\{a:=-2,\,b:=-5,\,c:=-169\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_37` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_37`.

**Theorem 1.41 (facets6_38).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,-1)\,=\,[\{a:=1,\,b:=5,\,c:=1060\},\,\{a:=-1,\,b:=-5,\,c:=-92\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_38` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_38`.

**Theorem 1.42 (facets6_39).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,1)\,=\,[\{a:=-1,\,b:=5,\,c:=868\},\,\{a:=1,\,b:=-5,\,c:=100\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_39` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_39`.

**Theorem 1.43 (facets6_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,2)\,=\,[\{a:=-2,\,b:=5,\,c:=791\},\,\{a:=2,\,b:=-5,\,c:=215\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_40`.

**Theorem 1.44 (facets6_41).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,3)\,=\,[\{a:=-3,\,b:=5,\,c:=727\},\,\{a:=3,\,b:=-5,\,c:=343\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_41` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_41`.

**Theorem 1.45 (facets6_42).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,4)\,=\,[\{a:=-4,\,b:=5,\,c:=676\},\,\{a:=4,\,b:=-5,\,c:=484\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_42` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_42`.

**Theorem 1.46 (facets6_43).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(5,\,6)\,=\,[\{a:=-6,\,b:=5,\,c:=611\},\,\{a:=6,\,b:=-5,\,c:=803\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_43`.

**Theorem 1.47 (facets6_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(6,\,-5)\,=\,[\{a:=5,\,b:=6,\,c:=1763\},\,\{a:=-5,\,b:=-6,\,c:=-349\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_44`.

**Theorem 1.48 (facets6_45).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(6,\,-1)\,=\,[\{a:=1,\,b:=6,\,c:=1251\},\,\{a:=-1,\,b:=-6,\,c:=-93\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_45` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_45`.

**Theorem 1.49 (facets6_46).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(6,\,1)\,=\,[\{a:=-1,\,b:=6,\,c:=1059\},\,\{a:=1,\,b:=-6,\,c:=99\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_46` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_46`.

**Theorem 1.50 (facets6_47).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens6}\,(6,\,5)\,=\,[\{a:=-5,\,b:=6,\,c:=803\},\,\{a:=5,\,b:=-6,\,c:=611\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_47` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_47`.

**Theorem 1.51 (facets6_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit6}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets6_eq`.

**Theorem 1.52 (rows6_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_0`.

**Theorem 1.53 (rows6_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_4`.

**Theorem 1.54 (rows6_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_8`.

**Theorem 1.55 (rows6_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_12`.

**Theorem 1.56 (rows6_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_16`.

**Theorem 1.57 (rows6_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_20`.

**Theorem 1.58 (rows6_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_24`.

**Theorem 1.59 (rows6_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_28`.

**Theorem 1.60 (rows6_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,32\,36$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_32`.

**Theorem 1.61 (rows6_covered_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,36\,40$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_36`.

**Theorem 1.62 (rows6_covered_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,40\,44$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_40`.

**Theorem 1.63 (rows6_covered_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,44\,48$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_44`.

**Theorem 1.64 (rows6_covered_48).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,48\,52$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_48`.

**Theorem 1.65 (rows6_covered_52).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,52\,56$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_52` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_52`.

**Theorem 1.66 (rows6_covered_56).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,56\,60$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_56` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_56`.

**Theorem 1.67 (rows6_covered_60).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,60\,64$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_60` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_60`.

**Theorem 1.68 (rows6_covered_64).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,64\,68$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_64`.

**Theorem 1.69 (rows6_covered_68).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,68\,72$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_68` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_68`.

**Theorem 1.70 (rows6_covered_72).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,72\,76$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_72` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_72`.

**Theorem 1.71 (rows6_covered_76).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,76\,80$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_76` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_76`.

**Theorem 1.72 (rows6_covered_80).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,80\,84$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_80` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_80`.

**Theorem 1.73 (rows6_covered_84).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,84\,88$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_84` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_84`.

**Theorem 1.74 (rows6_covered_88).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,88\,92$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_88` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_88`.

**Theorem 1.75 (rows6_covered_92).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,92\,96$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_92` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_92`.

**Theorem 1.76 (rows6_covered_96).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,96\,100$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_96` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_96`.

**Theorem 1.77 (rows6_covered_100).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,100\,104$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_100` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_100`.

**Theorem 1.78 (rows6_covered_104).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,104\,108$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_104` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_104`.

**Theorem 1.79 (rows6_covered_108).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,108\,112$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_108` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_108`.

**Theorem 1.80 (rows6_covered_112).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,112\,116$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_112`.

**Theorem 1.81 (rows6_covered_116).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,116\,120$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_116` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_116`.

**Theorem 1.82 (rows6_covered_120).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,120\,124$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_120` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_120`.

**Theorem 1.83 (rows6_covered_124).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,124\,128$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_124` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_124`.

**Theorem 1.84 (rows6_covered_128).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,128\,132$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_128` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_128`.

**Theorem 1.85 (rows6_covered_132).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,132\,136$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_132` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_132`.

**Theorem 1.86 (rows6_covered_136).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,136\,140$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_136` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_136`.

**Theorem 1.87 (rows6_covered_140).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,140\,144$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_140` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_140`.

**Theorem 1.88 (rows6_covered_144).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,144\,148$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_144` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_144`.

**Theorem 1.89 (rows6_covered_148).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,148\,152$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_148` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_148`.

**Theorem 1.90 (rows6_covered_152).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,152\,156$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_152` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_152`.

**Theorem 1.91 (rows6_covered_156).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,156\,160$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_156` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_156`.

**Theorem 1.92 (rows6_covered_160).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,160\,164$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_160` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_160`.

**Theorem 1.93 (rows6_covered_164).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,164\,168$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_164` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_164`.

**Theorem 1.94 (rows6_covered_168).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,168\,172$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_168` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_168`.

**Theorem 1.95 (rows6_covered_172).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,172\,176$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_172` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_172`.

**Theorem 1.96 (rows6_covered_176).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,176\,180$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_176` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_176`.

**Theorem 1.97 (rows6_covered_180).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,180\,184$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_180` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_180`.

**Theorem 1.98 (rows6_covered_184).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,184\,188$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_184` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_184`.

**Theorem 1.99 (rows6_covered_188).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,188\,192$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_188` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_188`.

**Theorem 1.100 (rows6_covered_192).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,192\,193$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_192` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered_192`.

**Theorem 1.101 (rows6_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,192\,\mathrm{MehrdadSixBases}.\mathrm{rows6}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,6\,192)\,6\,192\,\mathrm{cast}\,j)\,0\,193$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows6_covered`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.dirs6_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_10`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_11`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_13`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_14`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_15`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_17`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_18`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_19`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_21`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_22`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_23`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_25`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_26`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_27`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_29`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_30`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_31`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_33`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_34`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_35`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_37`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_38`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_39`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_41`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_42`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_43`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_45`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_46`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_47`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_7`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_9`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.facets6_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.gens6_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_100`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_104`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_108`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_112`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_116`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_120`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_124`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_128`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_132`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_136`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_140`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_144`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_148`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_152`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_156`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_160`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_164`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_168`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_172`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_176`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_180`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_184`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_188`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_192`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_48`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_52`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_56`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_60`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_64`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_68`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_72`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_76`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_80`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_84`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_88`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_92`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.rows6_covered_96`
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker](RowChecker.md)
