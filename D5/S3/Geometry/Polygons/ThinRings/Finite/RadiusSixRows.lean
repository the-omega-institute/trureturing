/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Exact clipped intervals for the radius-six row certificate. -/

module

import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker

/-! Exact clipped intervals for the radius-six row certificate. -/

namespace MehrdadSixBases

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def rows6 : PackedRows where
  outerLo := 57513151096229284014810659344020373982285614859158270012984092004641398514571263217159798743102380704315018783445467955305527849172158510843951328809335947985049362147334724028931724660483823062986748463471414914937030323916225190846590866624515847183552971093677190776927389184312178988023013111106301169166165296234942104716737684749045671496886150460064406405392018683300309055529192758676690578055874364560914416676709734981982110085829162966372661575640907703056354855263876986868265578539936738715939662875184144483845680916613546461150174463717264896940040627001342040825437
  outerHi := 58084649921166362370163521258420320517118503767214899494609129899115551336389943278186950805522161649994167080514589095555595508889638115060903976243518635692940429265875791863964853627345896146524426742371055109202110641882644912057299569551543155171988537033291336230816686624405622499562309242474204599552584352573997438992306211908021471807846967683497192207071625220089711825927607410079448743037979226060242565030916886993631934030906010009249605552731635925716195181475783649374204715726020763936735766997584961978104328725925449567848209423265899004560699255361095032481379
  innerLo := 48767822304213788318668953679544697791701964302449248072898528893759164408408511859648175656066618779325859334356564421338395102788798833925907416367226553893452229334752838777063082677380382675533741392409755562468787476130774775329179258543678564574618803807887025361543596365998266047828588496161351491708177585304760262372101734804539513533317835676693051746031582498187193183506655645432027400703925348843505578754559426655696281714223720350968795616839847370380108702835099985149924152417268939017672314271226737346412826135538040950181791530263390015999883647591099959608833
  innerHi := 48672758323113956372628116148091207712639329569433781323118465222296196654456722894640851587399798096740991093258946134716570566870041328912886021273711325264876161870990584598047931754739884350009320983608633680152163618464220711089299263575743678946324143196176334777453540042024669904430595075867838867222511768734923466874393480445662128225191573189039918241274632870760805581137851032382948026851037850426276075446281847869158581049655174270816026744569524703682455222698657737546392951659351109284827306114775558906620366219255626486326189004285268227944107478203489873035776

/-- Finite replay at radius 6. -/
private def dirs6 : List Point := [
  (0, 1), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2),
  (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
  (1, 5), (1, 6), (2, -5), (2, -3), (2, -1), (2, 1),
  (2, 3), (2, 5), (3, -5), (3, -4), (3, -2), (3, -1),
  (3, 1), (3, 2), (3, 4), (3, 5), (4, -5), (4, -3),
  (4, -1), (4, 1), (4, 3), (4, 5), (5, -6), (5, -4),
  (5, -3), (5, -2), (5, -1), (5, 1), (5, 2), (5, 3),
  (5, 4), (5, 6), (6, -5), (6, -1), (6, 1), (6, 5)
]
private theorem dirs6_eq : directions 6 = dirs6 := by
  decide +kernel

private def gens6 : List Point := [
  (0, 6), (1, -6), (1, -5), (1, -4), (2, -6), (3, -6),
  (6, -6), (6, 0), (6, 6), (3, 6), (2, 6), (1, 4),
  (1, 5), (1, 6), (2, -5), (4, -6), (6, -3), (6, 3),
  (4, 6), (2, 5), (3, -5), (3, -4), (6, -4), (6, -2),
  (6, 2), (6, 4), (3, 4), (3, 5), (4, -5), (4, -3),
  (4, -1), (4, 1), (4, 3), (4, 5), (5, -6), (5, -4),
  (5, -3), (5, -2), (5, -1), (5, 1), (5, 2), (5, 3),
  (5, 4), (5, 6), (6, -5), (6, -1), (6, 1), (6, 5)
]
private theorem gens6_eq : generators 6 = gens6 := by
  rw [generators, dirs6_eq]
  decide +kernel

private theorem facets6_0 : facetPair gens6 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 192⟩] := by decide +kernel
private theorem facets6_1 : facetPair gens6 (1, -6) =
    [⟨6, 1, 1251⟩, ⟨-6, -1, -93⟩] := by decide +kernel
private theorem facets6_2 : facetPair gens6 (1, -5) =
    [⟨5, 1, 1060⟩, ⟨-5, -1, -92⟩] := by decide +kernel
private theorem facets6_3 : facetPair gens6 (1, -4) =
    [⟨4, 1, 870⟩, ⟨-4, -1, -90⟩] := by decide +kernel
private theorem facets6_4 : facetPair gens6 (1, -3) =
    [⟨3, 1, 681⟩, ⟨-3, -1, -87⟩] := by decide +kernel
private theorem facets6_5 : facetPair gens6 (1, -2) =
    [⟨2, 1, 495⟩, ⟨-2, -1, -81⟩] := by decide +kernel
private theorem facets6_6 : facetPair gens6 (1, -1) =
    [⟨1, 1, 320⟩, ⟨-1, -1, -64⟩] := by decide +kernel
private theorem facets6_7 : facetPair gens6 (1, 0) =
    [⟨0, 1, 192⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets6_8 : facetPair gens6 (1, 1) =
    [⟨-1, 1, 128⟩, ⟨1, -1, 128⟩] := by decide +kernel
private theorem facets6_9 : facetPair gens6 (1, 2) =
    [⟨-2, 1, 111⟩, ⟨2, -1, 303⟩] := by decide +kernel
private theorem facets6_10 : facetPair gens6 (1, 3) =
    [⟨-3, 1, 105⟩, ⟨3, -1, 489⟩] := by decide +kernel
private theorem facets6_11 : facetPair gens6 (1, 4) =
    [⟨-4, 1, 102⟩, ⟨4, -1, 678⟩] := by decide +kernel
private theorem facets6_12 : facetPair gens6 (1, 5) =
    [⟨-5, 1, 100⟩, ⟨5, -1, 868⟩] := by decide +kernel
private theorem facets6_13 : facetPair gens6 (1, 6) =
    [⟨-6, 1, 99⟩, ⟨6, -1, 1059⟩] := by decide +kernel
private theorem facets6_14 : facetPair gens6 (2, -5) =
    [⟨5, 2, 1175⟩, ⟨-5, -2, -169⟩] := by decide +kernel
private theorem facets6_15 : facetPair gens6 (2, -3) =
    [⟨3, 2, 809⟩, ⟨-3, -2, -151⟩] := by decide +kernel
private theorem facets6_16 : facetPair gens6 (2, -1) =
    [⟨1, 2, 495⟩, ⟨-1, -2, -81⟩] := by decide +kernel
private theorem facets6_17 : facetPair gens6 (2, 1) =
    [⟨-1, 2, 303⟩, ⟨1, -2, 111⟩] := by decide +kernel
private theorem facets6_18 : facetPair gens6 (2, 3) =
    [⟨-3, 2, 233⟩, ⟨3, -2, 425⟩] := by decide +kernel
private theorem facets6_19 : facetPair gens6 (2, 5) =
    [⟨-5, 2, 215⟩, ⟨5, -2, 791⟩] := by decide +kernel
private theorem facets6_20 : facetPair gens6 (3, -5) =
    [⟨5, 3, 1303⟩, ⟨-5, -3, -233⟩] := by decide +kernel
private theorem facets6_21 : facetPair gens6 (3, -4) =
    [⟨4, 3, 1126⟩, ⟨-4, -3, -218⟩] := by decide +kernel
private theorem facets6_22 : facetPair gens6 (3, -2) =
    [⟨2, 3, 809⟩, ⟨-2, -3, -151⟩] := by decide +kernel
private theorem facets6_23 : facetPair gens6 (3, -1) =
    [⟨1, 3, 681⟩, ⟨-1, -3, -87⟩] := by decide +kernel
private theorem facets6_24 : facetPair gens6 (3, 1) =
    [⟨-1, 3, 489⟩, ⟨1, -3, 105⟩] := by decide +kernel
private theorem facets6_25 : facetPair gens6 (3, 2) =
    [⟨-2, 3, 425⟩, ⟨2, -3, 233⟩] := by decide +kernel
private theorem facets6_26 : facetPair gens6 (3, 4) =
    [⟨-4, 3, 358⟩, ⟨4, -3, 550⟩] := by decide +kernel
private theorem facets6_27 : facetPair gens6 (3, 5) =
    [⟨-5, 3, 343⟩, ⟨5, -3, 727⟩] := by decide +kernel
private theorem facets6_28 : facetPair gens6 (4, -5) =
    [⟨5, 4, 1444⟩, ⟨-5, -4, -284⟩] := by decide +kernel
private theorem facets6_29 : facetPair gens6 (4, -3) =
    [⟨3, 4, 1126⟩, ⟨-3, -4, -218⟩] := by decide +kernel
private theorem facets6_30 : facetPair gens6 (4, -1) =
    [⟨1, 4, 870⟩, ⟨-1, -4, -90⟩] := by decide +kernel
private theorem facets6_31 : facetPair gens6 (4, 1) =
    [⟨-1, 4, 678⟩, ⟨1, -4, 102⟩] := by decide +kernel
private theorem facets6_32 : facetPair gens6 (4, 3) =
    [⟨-3, 4, 550⟩, ⟨3, -4, 358⟩] := by decide +kernel
private theorem facets6_33 : facetPair gens6 (4, 5) =
    [⟨-5, 4, 484⟩, ⟨5, -4, 676⟩] := by decide +kernel
private theorem facets6_34 : facetPair gens6 (5, -6) =
    [⟨6, 5, 1763⟩, ⟨-6, -5, -349⟩] := by decide +kernel
private theorem facets6_35 : facetPair gens6 (5, -4) =
    [⟨4, 5, 1444⟩, ⟨-4, -5, -284⟩] := by decide +kernel
private theorem facets6_36 : facetPair gens6 (5, -3) =
    [⟨3, 5, 1303⟩, ⟨-3, -5, -233⟩] := by decide +kernel
private theorem facets6_37 : facetPair gens6 (5, -2) =
    [⟨2, 5, 1175⟩, ⟨-2, -5, -169⟩] := by decide +kernel
private theorem facets6_38 : facetPair gens6 (5, -1) =
    [⟨1, 5, 1060⟩, ⟨-1, -5, -92⟩] := by decide +kernel
private theorem facets6_39 : facetPair gens6 (5, 1) =
    [⟨-1, 5, 868⟩, ⟨1, -5, 100⟩] := by decide +kernel
private theorem facets6_40 : facetPair gens6 (5, 2) =
    [⟨-2, 5, 791⟩, ⟨2, -5, 215⟩] := by decide +kernel
private theorem facets6_41 : facetPair gens6 (5, 3) =
    [⟨-3, 5, 727⟩, ⟨3, -5, 343⟩] := by decide +kernel
private theorem facets6_42 : facetPair gens6 (5, 4) =
    [⟨-4, 5, 676⟩, ⟨4, -5, 484⟩] := by decide +kernel
private theorem facets6_43 : facetPair gens6 (5, 6) =
    [⟨-6, 5, 611⟩, ⟨6, -5, 803⟩] := by decide +kernel
private theorem facets6_44 : facetPair gens6 (6, -5) =
    [⟨5, 6, 1763⟩, ⟨-5, -6, -349⟩] := by decide +kernel
private theorem facets6_45 : facetPair gens6 (6, -1) =
    [⟨1, 6, 1251⟩, ⟨-1, -6, -93⟩] := by decide +kernel
private theorem facets6_46 : facetPair gens6 (6, 1) =
    [⟨-1, 6, 1059⟩, ⟨1, -6, 99⟩] := by decide +kernel
private theorem facets6_47 : facetPair gens6 (6, 5) =
    [⟨-5, 6, 803⟩, ⟨5, -6, 611⟩] := by decide +kernel

private def explicit6 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 192⟩,
  ⟨6, 1, 1251⟩, ⟨-6, -1, -93⟩,
  ⟨5, 1, 1060⟩, ⟨-5, -1, -92⟩,
  ⟨4, 1, 870⟩, ⟨-4, -1, -90⟩,
  ⟨3, 1, 681⟩, ⟨-3, -1, -87⟩,
  ⟨2, 1, 495⟩, ⟨-2, -1, -81⟩,
  ⟨1, 1, 320⟩, ⟨-1, -1, -64⟩,
  ⟨0, 1, 192⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 128⟩, ⟨1, -1, 128⟩,
  ⟨-2, 1, 111⟩, ⟨2, -1, 303⟩,
  ⟨-3, 1, 105⟩, ⟨3, -1, 489⟩,
  ⟨-4, 1, 102⟩, ⟨4, -1, 678⟩,
  ⟨-5, 1, 100⟩, ⟨5, -1, 868⟩,
  ⟨-6, 1, 99⟩, ⟨6, -1, 1059⟩,
  ⟨5, 2, 1175⟩, ⟨-5, -2, -169⟩,
  ⟨3, 2, 809⟩, ⟨-3, -2, -151⟩,
  ⟨1, 2, 495⟩, ⟨-1, -2, -81⟩,
  ⟨-1, 2, 303⟩, ⟨1, -2, 111⟩,
  ⟨-3, 2, 233⟩, ⟨3, -2, 425⟩,
  ⟨-5, 2, 215⟩, ⟨5, -2, 791⟩,
  ⟨5, 3, 1303⟩, ⟨-5, -3, -233⟩,
  ⟨4, 3, 1126⟩, ⟨-4, -3, -218⟩,
  ⟨2, 3, 809⟩, ⟨-2, -3, -151⟩,
  ⟨1, 3, 681⟩, ⟨-1, -3, -87⟩,
  ⟨-1, 3, 489⟩, ⟨1, -3, 105⟩,
  ⟨-2, 3, 425⟩, ⟨2, -3, 233⟩,
  ⟨-4, 3, 358⟩, ⟨4, -3, 550⟩,
  ⟨-5, 3, 343⟩, ⟨5, -3, 727⟩,
  ⟨5, 4, 1444⟩, ⟨-5, -4, -284⟩,
  ⟨3, 4, 1126⟩, ⟨-3, -4, -218⟩,
  ⟨1, 4, 870⟩, ⟨-1, -4, -90⟩,
  ⟨-1, 4, 678⟩, ⟨1, -4, 102⟩,
  ⟨-3, 4, 550⟩, ⟨3, -4, 358⟩,
  ⟨-5, 4, 484⟩, ⟨5, -4, 676⟩,
  ⟨6, 5, 1763⟩, ⟨-6, -5, -349⟩,
  ⟨4, 5, 1444⟩, ⟨-4, -5, -284⟩,
  ⟨3, 5, 1303⟩, ⟨-3, -5, -233⟩,
  ⟨2, 5, 1175⟩, ⟨-2, -5, -169⟩,
  ⟨1, 5, 1060⟩, ⟨-1, -5, -92⟩,
  ⟨-1, 5, 868⟩, ⟨1, -5, 100⟩,
  ⟨-2, 5, 791⟩, ⟨2, -5, 215⟩,
  ⟨-3, 5, 727⟩, ⟨3, -5, 343⟩,
  ⟨-4, 5, 676⟩, ⟨4, -5, 484⟩,
  ⟨-6, 5, 611⟩, ⟨6, -5, 803⟩,
  ⟨5, 6, 1763⟩, ⟨-5, -6, -349⟩,
  ⟨1, 6, 1251⟩, ⟨-1, -6, -93⟩,
  ⟨-1, 6, 1059⟩, ⟨1, -6, 99⟩,
  ⟨-5, 6, 803⟩, ⟨5, -6, 611⟩
] ++ boundingFacets 192

private theorem facets6_eq : facets 6 192 = explicit6 := by
  simp only [facets, explicit6, dirs6_eq, gens6_eq, dirs6,
    facets6_0, facets6_1, facets6_2, facets6_3, facets6_4, facets6_5, facets6_6,
    facets6_7, facets6_8, facets6_9, facets6_10, facets6_11, facets6_12, facets6_13,
    facets6_14, facets6_15, facets6_16, facets6_17, facets6_18, facets6_19, facets6_20,
    facets6_21, facets6_22, facets6_23, facets6_24, facets6_25, facets6_26, facets6_27,
    facets6_28, facets6_29, facets6_30, facets6_31, facets6_32, facets6_33, facets6_34,
    facets6_35, facets6_36, facets6_37, facets6_38, facets6_39, facets6_40, facets6_41,
    facets6_42, facets6_43, facets6_44, facets6_45, facets6_46, facets6_47,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows6_covered_0 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 0 4 := by
  have h : checkRows 6 192 rows6 0 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_4 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 4 8 := by
  have h : checkRows 6 192 rows6 4 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_8 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 8 12 := by
  have h : checkRows 6 192 rows6 8 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_12 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 12 16 := by
  have h : checkRows 6 192 rows6 12 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_16 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 16 20 := by
  have h : checkRows 6 192 rows6 16 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_20 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 20 24 := by
  have h : checkRows 6 192 rows6 20 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_24 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 24 28 := by
  have h : checkRows 6 192 rows6 24 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_28 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 28 32 := by
  have h : checkRows 6 192 rows6 28 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_32 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 32 36 := by
  have h : checkRows 6 192 rows6 32 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_36 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 36 40 := by
  have h : checkRows 6 192 rows6 36 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_40 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 40 44 := by
  have h : checkRows 6 192 rows6 40 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_44 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 44 48 := by
  have h : checkRows 6 192 rows6 44 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_48 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 48 52 := by
  have h : checkRows 6 192 rows6 48 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_52 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 52 56 := by
  have h : checkRows 6 192 rows6 52 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_56 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 56 60 := by
  have h : checkRows 6 192 rows6 56 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_60 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 60 64 := by
  have h : checkRows 6 192 rows6 60 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_64 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 64 68 := by
  have h : checkRows 6 192 rows6 64 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_68 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 68 72 := by
  have h : checkRows 6 192 rows6 68 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_72 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 72 76 := by
  have h : checkRows 6 192 rows6 72 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_76 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 76 80 := by
  have h : checkRows 6 192 rows6 76 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_80 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 80 84 := by
  have h : checkRows 6 192 rows6 80 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_84 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 84 88 := by
  have h : checkRows 6 192 rows6 84 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_88 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 88 92 := by
  have h : checkRows 6 192 rows6 88 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_92 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 92 96 := by
  have h : checkRows 6 192 rows6 92 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_96 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 96 100 := by
  have h : checkRows 6 192 rows6 96 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_100 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 100 104 := by
  have h : checkRows 6 192 rows6 100 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_104 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 104 108 := by
  have h : checkRows 6 192 rows6 104 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_108 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 108 112 := by
  have h : checkRows 6 192 rows6 108 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_112 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 112 116 := by
  have h : checkRows 6 192 rows6 112 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_116 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 116 120 := by
  have h : checkRows 6 192 rows6 116 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_120 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 120 124 := by
  have h : checkRows 6 192 rows6 120 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_124 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 124 128 := by
  have h : checkRows 6 192 rows6 124 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_128 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 128 132 := by
  have h : checkRows 6 192 rows6 128 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_132 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 132 136 := by
  have h : checkRows 6 192 rows6 132 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_136 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 136 140 := by
  have h : checkRows 6 192 rows6 136 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_140 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 140 144 := by
  have h : checkRows 6 192 rows6 140 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_144 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 144 148 := by
  have h : checkRows 6 192 rows6 144 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_148 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 148 152 := by
  have h : checkRows 6 192 rows6 148 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_152 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 152 156 := by
  have h : checkRows 6 192 rows6 152 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_156 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 156 160 := by
  have h : checkRows 6 192 rows6 156 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_160 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 160 164 := by
  have h : checkRows 6 192 rows6 160 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_164 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 164 168 := by
  have h : checkRows 6 192 rows6 164 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_168 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 168 172 := by
  have h : checkRows 6 192 rows6 168 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_172 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 172 176 := by
  have h : checkRows 6 192 rows6 172 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_176 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 176 180 := by
  have h : checkRows 6 192 rows6 176 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_180 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 180 184 := by
  have h : checkRows 6 192 rows6 180 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_184 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 184 188 := by
  have h : checkRows 6 192 rows6 184 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_188 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 188 192 := by
  have h : checkRows 6 192 rows6 188 4 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows6_covered_192 :
    OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 192 193 := by
  have h : checkRows 6 192 rows6 192 1 = true := by
    rw [checkRows, facets6_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows6_covered : OnRows (fun j => tableRow 192 rows6 j = calcRow (facets 6 192) 6 192 j) 0 193 :=
  (cover (cover (cover (cover (cover rows6_covered_0
            (cover rows6_covered_4
              rows6_covered_8))
          (cover rows6_covered_12
            (cover rows6_covered_16
              rows6_covered_20)))
        (cover (cover rows6_covered_24
            (cover rows6_covered_28
              rows6_covered_32))
          (cover rows6_covered_36
            (cover rows6_covered_40
              rows6_covered_44))))
      (cover (cover (cover rows6_covered_48
            (cover rows6_covered_52
              rows6_covered_56))
          (cover rows6_covered_60
            (cover rows6_covered_64
              rows6_covered_68)))
        (cover (cover rows6_covered_72
            (cover rows6_covered_76
              rows6_covered_80))
          (cover rows6_covered_84
            (cover rows6_covered_88
              rows6_covered_92)))))
    (cover (cover (cover (cover rows6_covered_96
            (cover rows6_covered_100
              rows6_covered_104))
          (cover rows6_covered_108
            (cover rows6_covered_112
              rows6_covered_116)))
        (cover (cover rows6_covered_120
            (cover rows6_covered_124
              rows6_covered_128))
          (cover rows6_covered_132
            (cover rows6_covered_136
              rows6_covered_140))))
      (cover (cover (cover rows6_covered_144
            (cover rows6_covered_148
              rows6_covered_152))
          (cover rows6_covered_156
            (cover rows6_covered_160
              rows6_covered_164)))
        (cover (cover rows6_covered_168
            (cover rows6_covered_172
              rows6_covered_176))
          (cover (cover rows6_covered_180
              rows6_covered_184)
            (cover rows6_covered_188
              rows6_covered_192))))))

end MehrdadSixBases
