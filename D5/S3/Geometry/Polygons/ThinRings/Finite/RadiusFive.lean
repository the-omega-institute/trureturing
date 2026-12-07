/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Kernel replay of the row certificate at radius five. -/

module

import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker

/-! Kernel replay of the row certificate at radius five. -/

namespace MehrdadSixBases

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def rows5 : PackedRows where
  outerLo := 12246921230622893428985892552507288968953986482037605907703231925195387230168067718170704890159190660270822109507522926922060589023527267178401028430524131253070122076039650433239394120011651648085745186323327741251932752832596435288753854573984978980403363308532149240852682406676400221132416640333662010573477919938100508435678297494423275578845615982303630664689605831230032214808902297150
  outerHi := 12353811162382261453288503232705927514864410237018096718704323236843999328329296163294201714995378919016493883598252163626940505717136536237168708514587836973006972008371336299160897403302367045702927704500381336710380412988701641395887191066283074600992650382324025247550367469275044814455111314371234256916506231800134011696156137521728823499153254442541959127473104527150770380985472721475
  innerLo := 10945512330972805252416555894608653510718470835125467305278538445157748192258247569246717005443396920887477729843078661625145389163112685756637791367974770753875466235720231748874114571719977776090899678437995310907061819831310549624021672404788838040773920089213031141357394015854286681077924407398998330631183594196778453660039133842353368840448115077499459079191536697584619022905167578625
  innerHi := 10924176049625879706007109007714999326647034991849783666865544153555295491246692818092846129134620747401352731153839734543334456276998187998647713774421736668430679976162388782116143975575762110512914088552975891993314067310701474950102045340063837085124483098143630563081100465098804586424503904749354957185677800352205154274930165864524874123948492820832411460191487436048306214375784972800

private def dirs5 : List Point := [
  (0, 1), (1, -5), (1, -4), (1, -3), (1, -2), (1, -1),
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
  (2, -5), (2, -3), (2, -1), (2, 1), (2, 3), (2, 5),
  (3, -5), (3, -4), (3, -2), (3, -1), (3, 1), (3, 2),
  (3, 4), (3, 5), (4, -5), (4, -3), (4, -1), (4, 1),
  (4, 3), (4, 5), (5, -4), (5, -3), (5, -2), (5, -1),
  (5, 1), (5, 2), (5, 3), (5, 4)
]
private theorem dirs5_eq : directions 5 = dirs5 := by
  decide +kernel

private def gens5 : List Point := [
  (0, 5), (1, -5), (1, -4), (1, -3), (2, -4), (5, -5),
  (5, 0), (5, 5), (2, 4), (1, 3), (1, 4), (1, 5),
  (2, -5), (2, -3), (4, -2), (4, 2), (2, 3), (2, 5),
  (3, -5), (3, -4), (3, -2), (3, -1), (3, 1), (3, 2),
  (3, 4), (3, 5), (4, -5), (4, -3), (4, -1), (4, 1),
  (4, 3), (4, 5), (5, -4), (5, -3), (5, -2), (5, -1),
  (5, 1), (5, 2), (5, 3), (5, 4)
]
private theorem gens5_eq : generators 5 = gens5 := by
  rw [generators, dirs5_eq]
  decide +kernel

private theorem facets5_0 : facetPair gens5 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 129⟩] := by decide +kernel
private theorem facets5_1 : facetPair gens5 (1, -5) =
    [⟨5, 1, 712⟩, ⟨-5, -1, -62⟩] := by decide +kernel
private theorem facets5_2 : facetPair gens5 (1, -4) =
    [⟨4, 1, 584⟩, ⟨-4, -1, -61⟩] := by decide +kernel
private theorem facets5_3 : facetPair gens5 (1, -3) =
    [⟨3, 1, 457⟩, ⟨-3, -1, -59⟩] := by decide +kernel
private theorem facets5_4 : facetPair gens5 (1, -2) =
    [⟨2, 1, 332⟩, ⟨-2, -1, -55⟩] := by decide +kernel
private theorem facets5_5 : facetPair gens5 (1, -1) =
    [⟨1, 1, 215⟩, ⟨-1, -1, -43⟩] := by decide +kernel
private theorem facets5_6 : facetPair gens5 (1, 0) =
    [⟨0, 1, 129⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets5_7 : facetPair gens5 (1, 1) =
    [⟨-1, 1, 86⟩, ⟨1, -1, 86⟩] := by decide +kernel
private theorem facets5_8 : facetPair gens5 (1, 2) =
    [⟨-2, 1, 74⟩, ⟨2, -1, 203⟩] := by decide +kernel
private theorem facets5_9 : facetPair gens5 (1, 3) =
    [⟨-3, 1, 70⟩, ⟨3, -1, 328⟩] := by decide +kernel
private theorem facets5_10 : facetPair gens5 (1, 4) =
    [⟨-4, 1, 68⟩, ⟨4, -1, 455⟩] := by decide +kernel
private theorem facets5_11 : facetPair gens5 (1, 5) =
    [⟨-5, 1, 67⟩, ⟨5, -1, 583⟩] := by decide +kernel
private theorem facets5_12 : facetPair gens5 (2, -5) =
    [⟨5, 2, 788⟩, ⟨-5, -2, -115⟩] := by decide +kernel
private theorem facets5_13 : facetPair gens5 (2, -3) =
    [⟨3, 2, 543⟩, ⟨-3, -2, -102⟩] := by decide +kernel
private theorem facets5_14 : facetPair gens5 (2, -1) =
    [⟨1, 2, 332⟩, ⟨-1, -2, -55⟩] := by decide +kernel
private theorem facets5_15 : facetPair gens5 (2, 1) =
    [⟨-1, 2, 203⟩, ⟨1, -2, 74⟩] := by decide +kernel
private theorem facets5_16 : facetPair gens5 (2, 3) =
    [⟨-3, 2, 156⟩, ⟨3, -2, 285⟩] := by decide +kernel
private theorem facets5_17 : facetPair gens5 (2, 5) =
    [⟨-5, 2, 143⟩, ⟨5, -2, 530⟩] := by decide +kernel
private theorem facets5_18 : facetPair gens5 (3, -5) =
    [⟨5, 3, 874⟩, ⟨-5, -3, -158⟩] := by decide +kernel
private theorem facets5_19 : facetPair gens5 (3, -4) =
    [⟨4, 3, 756⟩, ⟨-4, -3, -147⟩] := by decide +kernel
private theorem facets5_20 : facetPair gens5 (3, -2) =
    [⟨2, 3, 543⟩, ⟨-2, -3, -102⟩] := by decide +kernel
private theorem facets5_21 : facetPair gens5 (3, -1) =
    [⟨1, 3, 457⟩, ⟨-1, -3, -59⟩] := by decide +kernel
private theorem facets5_22 : facetPair gens5 (3, 1) =
    [⟨-1, 3, 328⟩, ⟨1, -3, 70⟩] := by decide +kernel
private theorem facets5_23 : facetPair gens5 (3, 2) =
    [⟨-2, 3, 285⟩, ⟨2, -3, 156⟩] := by decide +kernel
private theorem facets5_24 : facetPair gens5 (3, 4) =
    [⟨-4, 3, 240⟩, ⟨4, -3, 369⟩] := by decide +kernel
private theorem facets5_25 : facetPair gens5 (3, 5) =
    [⟨-5, 3, 229⟩, ⟨5, -3, 487⟩] := by decide +kernel
private theorem facets5_26 : facetPair gens5 (4, -5) =
    [⟨5, 4, 970⟩, ⟨-5, -4, -191⟩] := by decide +kernel
private theorem facets5_27 : facetPair gens5 (4, -3) =
    [⟨3, 4, 756⟩, ⟨-3, -4, -147⟩] := by decide +kernel
private theorem facets5_28 : facetPair gens5 (4, -1) =
    [⟨1, 4, 584⟩, ⟨-1, -4, -61⟩] := by decide +kernel
private theorem facets5_29 : facetPair gens5 (4, 1) =
    [⟨-1, 4, 455⟩, ⟨1, -4, 68⟩] := by decide +kernel
private theorem facets5_30 : facetPair gens5 (4, 3) =
    [⟨-3, 4, 369⟩, ⟨3, -4, 240⟩] := by decide +kernel
private theorem facets5_31 : facetPair gens5 (4, 5) =
    [⟨-5, 4, 325⟩, ⟨5, -4, 454⟩] := by decide +kernel
private theorem facets5_32 : facetPair gens5 (5, -4) =
    [⟨4, 5, 970⟩, ⟨-4, -5, -191⟩] := by decide +kernel
private theorem facets5_33 : facetPair gens5 (5, -3) =
    [⟨3, 5, 874⟩, ⟨-3, -5, -158⟩] := by decide +kernel
private theorem facets5_34 : facetPair gens5 (5, -2) =
    [⟨2, 5, 788⟩, ⟨-2, -5, -115⟩] := by decide +kernel
private theorem facets5_35 : facetPair gens5 (5, -1) =
    [⟨1, 5, 712⟩, ⟨-1, -5, -62⟩] := by decide +kernel
private theorem facets5_36 : facetPair gens5 (5, 1) =
    [⟨-1, 5, 583⟩, ⟨1, -5, 67⟩] := by decide +kernel
private theorem facets5_37 : facetPair gens5 (5, 2) =
    [⟨-2, 5, 530⟩, ⟨2, -5, 143⟩] := by decide +kernel
private theorem facets5_38 : facetPair gens5 (5, 3) =
    [⟨-3, 5, 487⟩, ⟨3, -5, 229⟩] := by decide +kernel
private theorem facets5_39 : facetPair gens5 (5, 4) =
    [⟨-4, 5, 454⟩, ⟨4, -5, 325⟩] := by decide +kernel

private def explicit5 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 129⟩,
  ⟨5, 1, 712⟩, ⟨-5, -1, -62⟩,
  ⟨4, 1, 584⟩, ⟨-4, -1, -61⟩,
  ⟨3, 1, 457⟩, ⟨-3, -1, -59⟩,
  ⟨2, 1, 332⟩, ⟨-2, -1, -55⟩,
  ⟨1, 1, 215⟩, ⟨-1, -1, -43⟩,
  ⟨0, 1, 129⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 86⟩, ⟨1, -1, 86⟩,
  ⟨-2, 1, 74⟩, ⟨2, -1, 203⟩,
  ⟨-3, 1, 70⟩, ⟨3, -1, 328⟩,
  ⟨-4, 1, 68⟩, ⟨4, -1, 455⟩,
  ⟨-5, 1, 67⟩, ⟨5, -1, 583⟩,
  ⟨5, 2, 788⟩, ⟨-5, -2, -115⟩,
  ⟨3, 2, 543⟩, ⟨-3, -2, -102⟩,
  ⟨1, 2, 332⟩, ⟨-1, -2, -55⟩,
  ⟨-1, 2, 203⟩, ⟨1, -2, 74⟩,
  ⟨-3, 2, 156⟩, ⟨3, -2, 285⟩,
  ⟨-5, 2, 143⟩, ⟨5, -2, 530⟩,
  ⟨5, 3, 874⟩, ⟨-5, -3, -158⟩,
  ⟨4, 3, 756⟩, ⟨-4, -3, -147⟩,
  ⟨2, 3, 543⟩, ⟨-2, -3, -102⟩,
  ⟨1, 3, 457⟩, ⟨-1, -3, -59⟩,
  ⟨-1, 3, 328⟩, ⟨1, -3, 70⟩,
  ⟨-2, 3, 285⟩, ⟨2, -3, 156⟩,
  ⟨-4, 3, 240⟩, ⟨4, -3, 369⟩,
  ⟨-5, 3, 229⟩, ⟨5, -3, 487⟩,
  ⟨5, 4, 970⟩, ⟨-5, -4, -191⟩,
  ⟨3, 4, 756⟩, ⟨-3, -4, -147⟩,
  ⟨1, 4, 584⟩, ⟨-1, -4, -61⟩,
  ⟨-1, 4, 455⟩, ⟨1, -4, 68⟩,
  ⟨-3, 4, 369⟩, ⟨3, -4, 240⟩,
  ⟨-5, 4, 325⟩, ⟨5, -4, 454⟩,
  ⟨4, 5, 970⟩, ⟨-4, -5, -191⟩,
  ⟨3, 5, 874⟩, ⟨-3, -5, -158⟩,
  ⟨2, 5, 788⟩, ⟨-2, -5, -115⟩,
  ⟨1, 5, 712⟩, ⟨-1, -5, -62⟩,
  ⟨-1, 5, 583⟩, ⟨1, -5, 67⟩,
  ⟨-2, 5, 530⟩, ⟨2, -5, 143⟩,
  ⟨-3, 5, 487⟩, ⟨3, -5, 229⟩,
  ⟨-4, 5, 454⟩, ⟨4, -5, 325⟩
] ++ boundingFacets 129

private theorem facets5_eq : facets 5 129 = explicit5 := by
  simp only [facets, explicit5, dirs5_eq, gens5_eq, dirs5,
    facets5_0, facets5_1, facets5_2, facets5_3, facets5_4, facets5_5, facets5_6,
    facets5_7, facets5_8, facets5_9, facets5_10, facets5_11, facets5_12, facets5_13,
    facets5_14, facets5_15, facets5_16, facets5_17, facets5_18, facets5_19, facets5_20,
    facets5_21, facets5_22, facets5_23, facets5_24, facets5_25, facets5_26, facets5_27,
    facets5_28, facets5_29, facets5_30, facets5_31, facets5_32, facets5_33, facets5_34,
    facets5_35, facets5_36, facets5_37, facets5_38, facets5_39,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows5_covered_0 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 0 4 := by
  have h : checkRows 5 129 rows5 0 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_4 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 4 8 := by
  have h : checkRows 5 129 rows5 4 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_8 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 8 12 := by
  have h : checkRows 5 129 rows5 8 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_12 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 12 16 := by
  have h : checkRows 5 129 rows5 12 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_16 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 16 20 := by
  have h : checkRows 5 129 rows5 16 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_20 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 20 24 := by
  have h : checkRows 5 129 rows5 20 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_24 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 24 28 := by
  have h : checkRows 5 129 rows5 24 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_28 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 28 32 := by
  have h : checkRows 5 129 rows5 28 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_32 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 32 36 := by
  have h : checkRows 5 129 rows5 32 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_36 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 36 40 := by
  have h : checkRows 5 129 rows5 36 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_40 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 40 44 := by
  have h : checkRows 5 129 rows5 40 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_44 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 44 48 := by
  have h : checkRows 5 129 rows5 44 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_48 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 48 52 := by
  have h : checkRows 5 129 rows5 48 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_52 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 52 56 := by
  have h : checkRows 5 129 rows5 52 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_56 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 56 60 := by
  have h : checkRows 5 129 rows5 56 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_60 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 60 64 := by
  have h : checkRows 5 129 rows5 60 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_64 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 64 68 := by
  have h : checkRows 5 129 rows5 64 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_68 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 68 72 := by
  have h : checkRows 5 129 rows5 68 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_72 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 72 76 := by
  have h : checkRows 5 129 rows5 72 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_76 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 76 80 := by
  have h : checkRows 5 129 rows5 76 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_80 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 80 84 := by
  have h : checkRows 5 129 rows5 80 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_84 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 84 88 := by
  have h : checkRows 5 129 rows5 84 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_88 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 88 92 := by
  have h : checkRows 5 129 rows5 88 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_92 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 92 96 := by
  have h : checkRows 5 129 rows5 92 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_96 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 96 100 := by
  have h : checkRows 5 129 rows5 96 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_100 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 100 104 := by
  have h : checkRows 5 129 rows5 100 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_104 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 104 108 := by
  have h : checkRows 5 129 rows5 104 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_108 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 108 112 := by
  have h : checkRows 5 129 rows5 108 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_112 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 112 116 := by
  have h : checkRows 5 129 rows5 112 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_116 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 116 120 := by
  have h : checkRows 5 129 rows5 116 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_120 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 120 124 := by
  have h : checkRows 5 129 rows5 120 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_124 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 124 128 := by
  have h : checkRows 5 129 rows5 124 4 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows5_covered_128 :
    OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 128 130 := by
  have h : checkRows 5 129 rows5 128 2 = true := by
    rw [checkRows, facets5_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows5_covered : OnRows (fun j => tableRow 129 rows5 j = calcRow (facets 5 129) 5 129 j) 0 130 :=
  (cover (cover (cover (cover (cover rows5_covered_0
            rows5_covered_4)
          (cover rows5_covered_8
            rows5_covered_12))
        (cover (cover rows5_covered_16
            rows5_covered_20)
          (cover rows5_covered_24
            rows5_covered_28)))
      (cover (cover (cover rows5_covered_32
            rows5_covered_36)
          (cover rows5_covered_40
            rows5_covered_44))
        (cover (cover rows5_covered_48
            rows5_covered_52)
          (cover rows5_covered_56
            rows5_covered_60))))
    (cover (cover (cover (cover rows5_covered_64
            rows5_covered_68)
          (cover rows5_covered_72
            rows5_covered_76))
        (cover (cover rows5_covered_80
            rows5_covered_84)
          (cover rows5_covered_88
            rows5_covered_92)))
      (cover (cover (cover rows5_covered_96
            rows5_covered_100)
          (cover rows5_covered_104
            rows5_covered_108))
        (cover (cover rows5_covered_112
            rows5_covered_116)
          (cover rows5_covered_120
            (cover rows5_covered_124
              rows5_covered_128))))))

private theorem count5_covered_0 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 0 2 := by
  have h : checkCounts 5 129 rows5 0 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_2 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 2 4 := by
  have h : checkCounts 5 129 rows5 2 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_4 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 4 6 := by
  have h : checkCounts 5 129 rows5 4 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_6 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 6 8 := by
  have h : checkCounts 5 129 rows5 6 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_8 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 8 10 := by
  have h : checkCounts 5 129 rows5 8 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_10 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 10 12 := by
  have h : checkCounts 5 129 rows5 10 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_12 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 12 14 := by
  have h : checkCounts 5 129 rows5 12 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_14 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 14 16 := by
  have h : checkCounts 5 129 rows5 14 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_16 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 16 18 := by
  have h : checkCounts 5 129 rows5 16 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_18 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 18 20 := by
  have h : checkCounts 5 129 rows5 18 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_20 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 20 22 := by
  have h : checkCounts 5 129 rows5 20 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_22 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 22 24 := by
  have h : checkCounts 5 129 rows5 22 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_24 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 24 26 := by
  have h : checkCounts 5 129 rows5 24 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_26 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 26 28 := by
  have h : checkCounts 5 129 rows5 26 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_28 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 28 30 := by
  have h : checkCounts 5 129 rows5 28 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_30 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 30 32 := by
  have h : checkCounts 5 129 rows5 30 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_32 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 32 34 := by
  have h : checkCounts 5 129 rows5 32 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_34 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 34 36 := by
  have h : checkCounts 5 129 rows5 34 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_36 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 36 38 := by
  have h : checkCounts 5 129 rows5 36 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_38 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 38 40 := by
  have h : checkCounts 5 129 rows5 38 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_40 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 40 42 := by
  have h : checkCounts 5 129 rows5 40 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_42 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 42 44 := by
  have h : checkCounts 5 129 rows5 42 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_44 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 44 46 := by
  have h : checkCounts 5 129 rows5 44 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_46 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 46 48 := by
  have h : checkCounts 5 129 rows5 46 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_48 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 48 50 := by
  have h : checkCounts 5 129 rows5 48 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_50 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 50 52 := by
  have h : checkCounts 5 129 rows5 50 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_52 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 52 54 := by
  have h : checkCounts 5 129 rows5 52 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_54 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 54 56 := by
  have h : checkCounts 5 129 rows5 54 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_56 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 56 58 := by
  have h : checkCounts 5 129 rows5 56 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_58 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 58 60 := by
  have h : checkCounts 5 129 rows5 58 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_60 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 60 62 := by
  have h : checkCounts 5 129 rows5 60 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_62 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 62 64 := by
  have h : checkCounts 5 129 rows5 62 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_64 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 64 66 := by
  have h : checkCounts 5 129 rows5 64 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_66 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 66 68 := by
  have h : checkCounts 5 129 rows5 66 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_68 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 68 70 := by
  have h : checkCounts 5 129 rows5 68 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_70 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 70 72 := by
  have h : checkCounts 5 129 rows5 70 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_72 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 72 74 := by
  have h : checkCounts 5 129 rows5 72 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_74 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 74 76 := by
  have h : checkCounts 5 129 rows5 74 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_76 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 76 78 := by
  have h : checkCounts 5 129 rows5 76 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_78 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 78 80 := by
  have h : checkCounts 5 129 rows5 78 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_80 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 80 82 := by
  have h : checkCounts 5 129 rows5 80 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_82 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 82 84 := by
  have h : checkCounts 5 129 rows5 82 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_84 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 84 86 := by
  have h : checkCounts 5 129 rows5 84 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_86 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 86 88 := by
  have h : checkCounts 5 129 rows5 86 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_88 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 88 90 := by
  have h : checkCounts 5 129 rows5 88 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_90 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 90 92 := by
  have h : checkCounts 5 129 rows5 90 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_92 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 92 94 := by
  have h : checkCounts 5 129 rows5 92 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_94 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 94 96 := by
  have h : checkCounts 5 129 rows5 94 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_96 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 96 98 := by
  have h : checkCounts 5 129 rows5 96 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_98 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 98 100 := by
  have h : checkCounts 5 129 rows5 98 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_100 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 100 102 := by
  have h : checkCounts 5 129 rows5 100 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_102 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 102 104 := by
  have h : checkCounts 5 129 rows5 102 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_104 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 104 106 := by
  have h : checkCounts 5 129 rows5 104 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_106 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 106 108 := by
  have h : checkCounts 5 129 rows5 106 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_108 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 108 110 := by
  have h : checkCounts 5 129 rows5 108 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_110 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 110 112 := by
  have h : checkCounts 5 129 rows5 110 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_112 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 112 114 := by
  have h : checkCounts 5 129 rows5 112 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_114 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 114 116 := by
  have h : checkCounts 5 129 rows5 114 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_116 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 116 118 := by
  have h : checkCounts 5 129 rows5 116 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_118 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 118 120 := by
  have h : checkCounts 5 129 rows5 118 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_120 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 120 122 := by
  have h : checkCounts 5 129 rows5 120 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_122 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 122 124 := by
  have h : checkCounts 5 129 rows5 122 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_124 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 124 126 := by
  have h : checkCounts 5 129 rows5 124 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_126 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 126 128 := by
  have h : checkCounts 5 129 rows5 126 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count5_covered_128 :
    OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 128 130 := by
  have h : checkCounts 5 129 rows5 128 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count5_covered : OnRows (fun j => checkRow 5 (tableRow 129 rows5) j = true) 0 130 :=
  (cover (cover (cover (cover (cover (cover count5_covered_0
              count5_covered_2)
            (cover count5_covered_4
              count5_covered_6))
          (cover (cover count5_covered_8
              count5_covered_10)
            (cover count5_covered_12
              count5_covered_14)))
        (cover (cover (cover count5_covered_16
              count5_covered_18)
            (cover count5_covered_20
              count5_covered_22))
          (cover (cover count5_covered_24
              count5_covered_26)
            (cover count5_covered_28
              count5_covered_30))))
      (cover (cover (cover (cover count5_covered_32
              count5_covered_34)
            (cover count5_covered_36
              count5_covered_38))
          (cover (cover count5_covered_40
              count5_covered_42)
            (cover count5_covered_44
              count5_covered_46)))
        (cover (cover (cover count5_covered_48
              count5_covered_50)
            (cover count5_covered_52
              count5_covered_54))
          (cover (cover count5_covered_56
              count5_covered_58)
            (cover count5_covered_60
              count5_covered_62)))))
    (cover (cover (cover (cover (cover count5_covered_64
              count5_covered_66)
            (cover count5_covered_68
              count5_covered_70))
          (cover (cover count5_covered_72
              count5_covered_74)
            (cover count5_covered_76
              count5_covered_78)))
        (cover (cover (cover count5_covered_80
              count5_covered_82)
            (cover count5_covered_84
              count5_covered_86))
          (cover (cover count5_covered_88
              count5_covered_90)
            (cover count5_covered_92
              count5_covered_94))))
      (cover (cover (cover (cover count5_covered_96
              count5_covered_98)
            (cover count5_covered_100
              count5_covered_102))
          (cover (cover count5_covered_104
              count5_covered_106)
            (cover count5_covered_108
              count5_covered_110)))
        (cover (cover (cover count5_covered_112
              count5_covered_114)
            (cover count5_covered_116
              count5_covered_118))
          (cover (cover count5_covered_120
              count5_covered_122)
            (cover count5_covered_124
              (cover count5_covered_126
                count5_covered_128)))))))

theorem base5 : BaseBound 5 129 :=
  baseBound_of_table (table := rows5)
    (fun j hj => rows5_covered j (by omega) (by omega))
    (fun j hj => count5_covered j (by omega) (by omega))

end MehrdadSixBases
