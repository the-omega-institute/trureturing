# The radius-five row certificate

## Abstract

The radius-five row certificate.

At n=5 and width 129, every decoded row on y=0 through 129 equals the pair of intervals obtained by clipping the outer halfplanes and their radius-6 erosions. The resulting closed shell neighborhoods all have at least Q(5)=61 sites.

## Lean proof declarations

**Theorem 1.1 (dirs5_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{directions}\,5\,=\,\mathrm{MehrdadSixBases}.\mathrm{dirs5}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.dirs5_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.dirs5_eq`.

**Theorem 1.2 (gens5_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{generators}\,5\,=\,\mathrm{MehrdadSixBases}.\mathrm{gens5}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.gens5_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.gens5_eq`.

**Theorem 1.3 (facets5_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(0,\,1)\,=\,[\{a:=-1,\,b:=0,\,c:=0\},\,\{a:=1,\,b:=0,\,c:=129\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_0`.

**Theorem 1.4 (facets5_1).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,-5)\,=\,[\{a:=5,\,b:=1,\,c:=712\},\,\{a:=-5,\,b:=-1,\,c:=-62\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_1`.

**Theorem 1.5 (facets5_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,-4)\,=\,[\{a:=4,\,b:=1,\,c:=584\},\,\{a:=-4,\,b:=-1,\,c:=-61\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_2`.

**Theorem 1.6 (facets5_3).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,-3)\,=\,[\{a:=3,\,b:=1,\,c:=457\},\,\{a:=-3,\,b:=-1,\,c:=-59\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_3`.

**Theorem 1.7 (facets5_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,-2)\,=\,[\{a:=2,\,b:=1,\,c:=332\},\,\{a:=-2,\,b:=-1,\,c:=-55\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_4`.

**Theorem 1.8 (facets5_5).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,-1)\,=\,[\{a:=1,\,b:=1,\,c:=215\},\,\{a:=-1,\,b:=-1,\,c:=-43\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_5`.

**Theorem 1.9 (facets5_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,0)\,=\,[\{a:=0,\,b:=1,\,c:=129\},\,\{a:=0,\,b:=-1,\,c:=0\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_6`.

**Theorem 1.10 (facets5_7).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,1)\,=\,[\{a:=-1,\,b:=1,\,c:=86\},\,\{a:=1,\,b:=-1,\,c:=86\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_7`.

**Theorem 1.11 (facets5_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,2)\,=\,[\{a:=-2,\,b:=1,\,c:=74\},\,\{a:=2,\,b:=-1,\,c:=203\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_8`.

**Theorem 1.12 (facets5_9).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,3)\,=\,[\{a:=-3,\,b:=1,\,c:=70\},\,\{a:=3,\,b:=-1,\,c:=328\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_9` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_9`.

**Theorem 1.13 (facets5_10).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,4)\,=\,[\{a:=-4,\,b:=1,\,c:=68\},\,\{a:=4,\,b:=-1,\,c:=455\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_10` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_10`.

**Theorem 1.14 (facets5_11).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(1,\,5)\,=\,[\{a:=-5,\,b:=1,\,c:=67\},\,\{a:=5,\,b:=-1,\,c:=583\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_11` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_11`.

**Theorem 1.15 (facets5_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,-5)\,=\,[\{a:=5,\,b:=2,\,c:=788\},\,\{a:=-5,\,b:=-2,\,c:=-115\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_12`.

**Theorem 1.16 (facets5_13).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,-3)\,=\,[\{a:=3,\,b:=2,\,c:=543\},\,\{a:=-3,\,b:=-2,\,c:=-102\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_13` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_13`.

**Theorem 1.17 (facets5_14).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,-1)\,=\,[\{a:=1,\,b:=2,\,c:=332\},\,\{a:=-1,\,b:=-2,\,c:=-55\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_14` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_14`.

**Theorem 1.18 (facets5_15).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,1)\,=\,[\{a:=-1,\,b:=2,\,c:=203\},\,\{a:=1,\,b:=-2,\,c:=74\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_15`.

**Theorem 1.19 (facets5_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,3)\,=\,[\{a:=-3,\,b:=2,\,c:=156\},\,\{a:=3,\,b:=-2,\,c:=285\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_16`.

**Theorem 1.20 (facets5_17).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(2,\,5)\,=\,[\{a:=-5,\,b:=2,\,c:=143\},\,\{a:=5,\,b:=-2,\,c:=530\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_17` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_17`.

**Theorem 1.21 (facets5_18).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,-5)\,=\,[\{a:=5,\,b:=3,\,c:=874\},\,\{a:=-5,\,b:=-3,\,c:=-158\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_18` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_18`.

**Theorem 1.22 (facets5_19).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,-4)\,=\,[\{a:=4,\,b:=3,\,c:=756\},\,\{a:=-4,\,b:=-3,\,c:=-147\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_19` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_19`.

**Theorem 1.23 (facets5_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,-2)\,=\,[\{a:=2,\,b:=3,\,c:=543\},\,\{a:=-2,\,b:=-3,\,c:=-102\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_20`.

**Theorem 1.24 (facets5_21).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,-1)\,=\,[\{a:=1,\,b:=3,\,c:=457\},\,\{a:=-1,\,b:=-3,\,c:=-59\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_21` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_21`.

**Theorem 1.25 (facets5_22).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,1)\,=\,[\{a:=-1,\,b:=3,\,c:=328\},\,\{a:=1,\,b:=-3,\,c:=70\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_22` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_22`.

**Theorem 1.26 (facets5_23).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,2)\,=\,[\{a:=-2,\,b:=3,\,c:=285\},\,\{a:=2,\,b:=-3,\,c:=156\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_23`.

**Theorem 1.27 (facets5_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,4)\,=\,[\{a:=-4,\,b:=3,\,c:=240\},\,\{a:=4,\,b:=-3,\,c:=369\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_24`.

**Theorem 1.28 (facets5_25).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(3,\,5)\,=\,[\{a:=-5,\,b:=3,\,c:=229\},\,\{a:=5,\,b:=-3,\,c:=487\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_25`.

**Theorem 1.29 (facets5_26).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,-5)\,=\,[\{a:=5,\,b:=4,\,c:=970\},\,\{a:=-5,\,b:=-4,\,c:=-191\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_26` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_26`.

**Theorem 1.30 (facets5_27).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,-3)\,=\,[\{a:=3,\,b:=4,\,c:=756\},\,\{a:=-3,\,b:=-4,\,c:=-147\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_27` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_27`.

**Theorem 1.31 (facets5_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,-1)\,=\,[\{a:=1,\,b:=4,\,c:=584\},\,\{a:=-1,\,b:=-4,\,c:=-61\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_28`.

**Theorem 1.32 (facets5_29).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,1)\,=\,[\{a:=-1,\,b:=4,\,c:=455\},\,\{a:=1,\,b:=-4,\,c:=68\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_29` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_29`.

**Theorem 1.33 (facets5_30).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,3)\,=\,[\{a:=-3,\,b:=4,\,c:=369\},\,\{a:=3,\,b:=-4,\,c:=240\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_30` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_30`.

**Theorem 1.34 (facets5_31).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(4,\,5)\,=\,[\{a:=-5,\,b:=4,\,c:=325\},\,\{a:=5,\,b:=-4,\,c:=454\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_31` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_31`.

**Theorem 1.35 (facets5_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,-4)\,=\,[\{a:=4,\,b:=5,\,c:=970\},\,\{a:=-4,\,b:=-5,\,c:=-191\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_32`.

**Theorem 1.36 (facets5_33).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,-3)\,=\,[\{a:=3,\,b:=5,\,c:=874\},\,\{a:=-3,\,b:=-5,\,c:=-158\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_33` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_33`.

**Theorem 1.37 (facets5_34).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,-2)\,=\,[\{a:=2,\,b:=5,\,c:=788\},\,\{a:=-2,\,b:=-5,\,c:=-115\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_34`.

**Theorem 1.38 (facets5_35).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,-1)\,=\,[\{a:=1,\,b:=5,\,c:=712\},\,\{a:=-1,\,b:=-5,\,c:=-62\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_35` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_35`.

**Theorem 1.39 (facets5_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,1)\,=\,[\{a:=-1,\,b:=5,\,c:=583\},\,\{a:=1,\,b:=-5,\,c:=67\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_36`.

**Theorem 1.40 (facets5_37).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,2)\,=\,[\{a:=-2,\,b:=5,\,c:=530\},\,\{a:=2,\,b:=-5,\,c:=143\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_37` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_37`.

**Theorem 1.41 (facets5_38).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,3)\,=\,[\{a:=-3,\,b:=5,\,c:=487\},\,\{a:=3,\,b:=-5,\,c:=229\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_38` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_38`.

**Theorem 1.42 (facets5_39).**

$$\mathrm{MehrdadSixBases}.\mathrm{facetPair}\,\mathrm{MehrdadSixBases}.\mathrm{gens5}\,(5,\,4)\,=\,[\{a:=-4,\,b:=5,\,c:=454\},\,\{a:=4,\,b:=-5,\,c:=325\}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_39` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_39`.

**Theorem 1.43 (facets5_eq).**

$$\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129\,=\,\mathrm{MehrdadSixBases}.\mathrm{explicit5}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facets5_eq`.

**Theorem 1.44 (rows5_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,0\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_0`.

**Theorem 1.45 (rows5_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,4\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_4`.

**Theorem 1.46 (rows5_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,8\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_8`.

**Theorem 1.47 (rows5_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,12\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_12`.

**Theorem 1.48 (rows5_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,16\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_16`.

**Theorem 1.49 (rows5_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,20\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_20`.

**Theorem 1.50 (rows5_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,24\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_24`.

**Theorem 1.51 (rows5_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,28\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_28`.

**Theorem 1.52 (rows5_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,32\,36$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_32`.

**Theorem 1.53 (rows5_covered_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,36\,40$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_36`.

**Theorem 1.54 (rows5_covered_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,40\,44$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_40`.

**Theorem 1.55 (rows5_covered_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,44\,48$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_44`.

**Theorem 1.56 (rows5_covered_48).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,48\,52$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_48`.

**Theorem 1.57 (rows5_covered_52).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,52\,56$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_52` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_52`.

**Theorem 1.58 (rows5_covered_56).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,56\,60$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_56` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_56`.

**Theorem 1.59 (rows5_covered_60).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,60\,64$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_60` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_60`.

**Theorem 1.60 (rows5_covered_64).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,64\,68$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_64`.

**Theorem 1.61 (rows5_covered_68).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,68\,72$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_68` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_68`.

**Theorem 1.62 (rows5_covered_72).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,72\,76$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_72` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_72`.

**Theorem 1.63 (rows5_covered_76).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,76\,80$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_76` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_76`.

**Theorem 1.64 (rows5_covered_80).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,80\,84$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_80` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_80`.

**Theorem 1.65 (rows5_covered_84).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,84\,88$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_84` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_84`.

**Theorem 1.66 (rows5_covered_88).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,88\,92$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_88` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_88`.

**Theorem 1.67 (rows5_covered_92).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,92\,96$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_92` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_92`.

**Theorem 1.68 (rows5_covered_96).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,96\,100$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_96` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_96`.

**Theorem 1.69 (rows5_covered_100).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,100\,104$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_100` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_100`.

**Theorem 1.70 (rows5_covered_104).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,104\,108$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_104` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_104`.

**Theorem 1.71 (rows5_covered_108).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,108\,112$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_108` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_108`.

**Theorem 1.72 (rows5_covered_112).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,112\,116$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_112`.

**Theorem 1.73 (rows5_covered_116).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,116\,120$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_116` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_116`.

**Theorem 1.74 (rows5_covered_120).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,120\,124$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_120` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_120`.

**Theorem 1.75 (rows5_covered_124).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,124\,128$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_124` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_124`.

**Theorem 1.76 (rows5_covered_128).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,128\,130$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_128` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered_128`.

**Theorem 1.77 (rows5_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,5\,129)\,5\,129\,\mathrm{cast}\,j)\,0\,130$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rows5_covered`.

**Theorem 1.78 (count5_covered_0).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,2$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_0`.

**Theorem 1.79 (count5_covered_2).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,2\,4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_2`.

**Theorem 1.80 (count5_covered_4).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,4\,6$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_4`.

**Theorem 1.81 (count5_covered_6).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,6\,8$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_6`.

**Theorem 1.82 (count5_covered_8).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,8\,10$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_8`.

**Theorem 1.83 (count5_covered_10).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,10\,12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_10` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_10`.

**Theorem 1.84 (count5_covered_12).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,12\,14$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_12`.

**Theorem 1.85 (count5_covered_14).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,14\,16$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_14` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_14`.

**Theorem 1.86 (count5_covered_16).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,16\,18$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_16` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_16`.

**Theorem 1.87 (count5_covered_18).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,18\,20$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_18` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_18`.

**Theorem 1.88 (count5_covered_20).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,20\,22$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_20`.

**Theorem 1.89 (count5_covered_22).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,22\,24$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_22` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_22`.

**Theorem 1.90 (count5_covered_24).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,24\,26$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_24`.

**Theorem 1.91 (count5_covered_26).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,26\,28$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_26` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_26`.

**Theorem 1.92 (count5_covered_28).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,28\,30$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_28` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_28`.

**Theorem 1.93 (count5_covered_30).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,30\,32$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_30` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_30`.

**Theorem 1.94 (count5_covered_32).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,32\,34$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_32` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_32`.

**Theorem 1.95 (count5_covered_34).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,34\,36$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_34`.

**Theorem 1.96 (count5_covered_36).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,36\,38$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_36`.

**Theorem 1.97 (count5_covered_38).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,38\,40$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_38` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_38`.

**Theorem 1.98 (count5_covered_40).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,40\,42$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_40` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_40`.

**Theorem 1.99 (count5_covered_42).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,42\,44$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_42` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_42`.

**Theorem 1.100 (count5_covered_44).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,44\,46$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_44`.

**Theorem 1.101 (count5_covered_46).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,46\,48$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_46` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_46`.

**Theorem 1.102 (count5_covered_48).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,48\,50$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_48`.

**Theorem 1.103 (count5_covered_50).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,50\,52$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_50` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_50`.

**Theorem 1.104 (count5_covered_52).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,52\,54$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_52` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_52`.

**Theorem 1.105 (count5_covered_54).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,54\,56$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_54` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_54`.

**Theorem 1.106 (count5_covered_56).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,56\,58$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_56` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_56`.

**Theorem 1.107 (count5_covered_58).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,58\,60$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_58` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_58`.

**Theorem 1.108 (count5_covered_60).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,60\,62$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_60` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_60`.

**Theorem 1.109 (count5_covered_62).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,62\,64$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_62` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_62`.

**Theorem 1.110 (count5_covered_64).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,64\,66$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_64`.

**Theorem 1.111 (count5_covered_66).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,66\,68$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_66` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_66`.

**Theorem 1.112 (count5_covered_68).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,68\,70$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_68` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_68`.

**Theorem 1.113 (count5_covered_70).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,70\,72$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_70` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_70`.

**Theorem 1.114 (count5_covered_72).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,72\,74$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_72` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_72`.

**Theorem 1.115 (count5_covered_74).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,74\,76$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_74` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_74`.

**Theorem 1.116 (count5_covered_76).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,76\,78$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_76` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_76`.

**Theorem 1.117 (count5_covered_78).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,78\,80$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_78` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_78`.

**Theorem 1.118 (count5_covered_80).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,80\,82$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_80` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_80`.

**Theorem 1.119 (count5_covered_82).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,82\,84$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_82` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_82`.

**Theorem 1.120 (count5_covered_84).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,84\,86$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_84` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_84`.

**Theorem 1.121 (count5_covered_86).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,86\,88$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_86` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_86`.

**Theorem 1.122 (count5_covered_88).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,88\,90$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_88` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_88`.

**Theorem 1.123 (count5_covered_90).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,90\,92$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_90` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_90`.

**Theorem 1.124 (count5_covered_92).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,92\,94$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_92` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_92`.

**Theorem 1.125 (count5_covered_94).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,94\,96$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_94` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_94`.

**Theorem 1.126 (count5_covered_96).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,96\,98$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_96` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_96`.

**Theorem 1.127 (count5_covered_98).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,98\,100$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_98` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_98`.

**Theorem 1.128 (count5_covered_100).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,100\,102$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_100` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_100`.

**Theorem 1.129 (count5_covered_102).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,102\,104$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_102` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_102`.

**Theorem 1.130 (count5_covered_104).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,104\,106$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_104` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_104`.

**Theorem 1.131 (count5_covered_106).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,106\,108$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_106` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_106`.

**Theorem 1.132 (count5_covered_108).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,108\,110$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_108` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_108`.

**Theorem 1.133 (count5_covered_110).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,110\,112$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_110` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_110`.

**Theorem 1.134 (count5_covered_112).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,112\,114$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_112`.

**Theorem 1.135 (count5_covered_114).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,114\,116$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_114` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_114`.

**Theorem 1.136 (count5_covered_116).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,116\,118$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_116` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_116`.

**Theorem 1.137 (count5_covered_118).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,118\,120$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_118` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_118`.

**Theorem 1.138 (count5_covered_120).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,120\,122$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_120` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_120`.

**Theorem 1.139 (count5_covered_122).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,122\,124$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_122` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_122`.

**Theorem 1.140 (count5_covered_124).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,124\,126$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_124` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_124`.

**Theorem 1.141 (count5_covered_126).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,126\,128$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_126` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_126`.

**Theorem 1.142 (count5_covered_128).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,128\,130$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_128` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered_128`.

**Theorem 1.143 (count5_covered).**

$$\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,(\mathrm{fun}\,j\,=>\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,5\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,129\,\mathrm{MehrdadSixBases}.\mathrm{rows5})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,0\,130$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.count5_covered`.

**Theorem 1.144 (base5).**

$$\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,5\,129$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.base5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.base5`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.base5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_10`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_100`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_102`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_104`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_106`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_108`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_110`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_112`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_114`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_116`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_118`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_120`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_122`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_124`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_126`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_128`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_14`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_18`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_22`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_26`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_30`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_34`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_38`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_42`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_46`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_48`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_50`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_52`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_54`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_56`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_58`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_60`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_62`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_64`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_66`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_68`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_70`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_72`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_74`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_76`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_78`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_80`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_82`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_84`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_86`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_88`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_90`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_92`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_94`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_96`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.count5_covered_98`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.dirs5_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_1`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_10`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_11`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_13`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_14`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_15`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_17`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_18`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_19`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_2`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_21`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_22`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_23`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_25`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_26`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_27`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_29`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_3`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_30`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_31`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_33`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_34`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_35`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_37`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_38`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_39`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_5`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_6`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_7`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_9`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.facets5_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.gens5_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_0`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_100`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_104`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_108`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_112`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_116`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_12`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_120`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_124`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_128`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_16`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_20`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_24`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_28`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_32`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_36`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_4`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_40`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_44`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_48`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_52`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_56`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_60`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_64`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_68`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_72`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_76`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_8`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_80`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_84`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_88`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_92`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.rows5_covered_96`
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker](RowChecker.md)
