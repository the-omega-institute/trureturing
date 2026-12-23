/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Kernel replay of the row certificates at radii one through four. -/

module

import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker

/-! Kernel replay of the row certificates at radii one through four. -/

namespace MehrdadSixBases

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def rows1 : PackedRows where
  outerLo := 551366951425
  outerHi := 552443842050
  innerLo := 551368001025
  innerHi := 550293209600

private def rows2 : PackedRows where
  outerLo := 687880034249430406810998949689078320645
  outerHi := 690546288839884346456082549037458793991
  innerLo := 682560524858882506489011214383347926529
  innerHi := 681229997516280598889626531351453237760

private def rows3 : PackedRows where
  outerLo := 1153801479082565393140979574943851968686727029763934938376691581173083684546730415482369305650892648975
  outerHi := 1160382482287854011120229115731461425227817731308425333753600187857930985871089837956132659537854879250
  innerLo := 1123156454288612141438686055849976190559989693279106932003190813983477602548939713738350588164964877825
  innerHi := 1120967065488821388348822293257957314167982676971791817030128969445561522039568897421954257722435699200

private def rows4 : PackedRows where
  outerLo := 2600268316128106856375116565348669540278711322160225996962913839093577180441739987019690815865442570460288955349224896809734104469866827958292977461059588266081075526414361685742662581352878925511421471
  outerHi := 2619460724552736991399230392156498757794829873399728937293609083850498283179999766372008960871294094794149287857407629138218807269197210455877664085703977134735630226549084886575545798037620141849091619
  innerLo := 2456624768687406473533845243316930032116058090855452520185697836022336722134044818477589869141654435165710876544185081701776787652281808069295590597297670072695119221329188723814205727068679974159910401
  innerHi := 2451836026448249714825788262556799493658346407918650403300122561506193913950489600589526121802340167644744265838553972199217772418937265343622645107554380477147386966598921742160535952241327804602909184

/-- Finite replay at radius 1. -/
private def dirs1 : List Point := [
  (0, 1), (1, -1), (1, 0), (1, 1)
]
private theorem dirs1_eq : directions 1 = dirs1 := by
  decide +kernel

private def gens1 : List Point := [
  (0, 1), (1, -1), (1, 0), (1, 1)
]
private theorem gens1_eq : generators 1 = gens1 := by
  rw [generators, dirs1_eq]
  decide +kernel

private theorem facets1_0 : facetPair gens1 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 3⟩] := by decide +kernel
private theorem facets1_1 : facetPair gens1 (1, -1) =
    [⟨1, 1, 5⟩, ⟨-1, -1, -1⟩] := by decide +kernel
private theorem facets1_2 : facetPair gens1 (1, 0) =
    [⟨0, 1, 3⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets1_3 : facetPair gens1 (1, 1) =
    [⟨-1, 1, 2⟩, ⟨1, -1, 2⟩] := by decide +kernel

private def explicit1 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 3⟩,
  ⟨1, 1, 5⟩, ⟨-1, -1, -1⟩,
  ⟨0, 1, 3⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 2⟩, ⟨1, -1, 2⟩
] ++ boundingFacets 3

private theorem facets1_eq : facets 1 3 = explicit1 := by
  simp only [facets, explicit1, dirs1_eq, gens1_eq, dirs1,
    facets1_0, facets1_1, facets1_2, facets1_3,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows1_covered_0 :
    OnRows (fun j => tableRow 3 rows1 j = calcRow (facets 1 3) 1 3 j) 0 4 := by
  have h : checkRows 1 3 rows1 0 4 = true := by
    rw [checkRows, facets1_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows1_covered : OnRows (fun j => tableRow 3 rows1 j = calcRow (facets 1 3) 1 3 j) 0 4 :=
  rows1_covered_0

private theorem count1_covered_0 :
    OnRows (fun j => checkRow 1 (tableRow 3 rows1) j = true) 0 4 := by
  have h : checkCounts 1 3 rows1 0 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count1_covered : OnRows (fun j => checkRow 1 (tableRow 3 rows1) j = true) 0 4 :=
  count1_covered_0

theorem base1 : BaseBound 1 3 :=
  baseBound_of_table (table := rows1)
    (fun j hj => rows1_covered j (by omega) (by omega))
    (fun j hj => count1_covered j (by omega) (by omega))

/-- Finite replay at radius 2. -/
private def dirs2 : List Point := [
  (0, 1), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2),
  (2, -1), (2, 1)
]
private theorem dirs2_eq : directions 2 = dirs2 := by
  decide +kernel

private def gens2 : List Point := [
  (0, 2), (1, -2), (2, -2), (2, 0), (2, 2), (1, 2),
  (2, -1), (2, 1)
]
private theorem gens2_eq : generators 2 = gens2 := by
  rw [generators, dirs2_eq]
  decide +kernel

private theorem facets2_0 : facetPair gens2 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 12⟩] := by decide +kernel
private theorem facets2_1 : facetPair gens2 (1, -2) =
    [⟨2, 1, 31⟩, ⟨-2, -1, -5⟩] := by decide +kernel
private theorem facets2_2 : facetPair gens2 (1, -1) =
    [⟨1, 1, 20⟩, ⟨-1, -1, -4⟩] := by decide +kernel
private theorem facets2_3 : facetPair gens2 (1, 0) =
    [⟨0, 1, 12⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets2_4 : facetPair gens2 (1, 1) =
    [⟨-1, 1, 8⟩, ⟨1, -1, 8⟩] := by decide +kernel
private theorem facets2_5 : facetPair gens2 (1, 2) =
    [⟨-2, 1, 7⟩, ⟨2, -1, 19⟩] := by decide +kernel
private theorem facets2_6 : facetPair gens2 (2, -1) =
    [⟨1, 2, 31⟩, ⟨-1, -2, -5⟩] := by decide +kernel
private theorem facets2_7 : facetPair gens2 (2, 1) =
    [⟨-1, 2, 19⟩, ⟨1, -2, 7⟩] := by decide +kernel

private def explicit2 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 12⟩,
  ⟨2, 1, 31⟩, ⟨-2, -1, -5⟩,
  ⟨1, 1, 20⟩, ⟨-1, -1, -4⟩,
  ⟨0, 1, 12⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 8⟩, ⟨1, -1, 8⟩,
  ⟨-2, 1, 7⟩, ⟨2, -1, 19⟩,
  ⟨1, 2, 31⟩, ⟨-1, -2, -5⟩,
  ⟨-1, 2, 19⟩, ⟨1, -2, 7⟩
] ++ boundingFacets 12

private theorem facets2_eq : facets 2 12 = explicit2 := by
  simp only [facets, explicit2, dirs2_eq, gens2_eq, dirs2,
    facets2_0, facets2_1, facets2_2, facets2_3, facets2_4, facets2_5, facets2_6,
    facets2_7,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows2_covered_0 :
    OnRows (fun j => tableRow 12 rows2 j = calcRow (facets 2 12) 2 12 j) 0 4 := by
  have h : checkRows 2 12 rows2 0 4 = true := by
    rw [checkRows, facets2_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows2_covered_4 :
    OnRows (fun j => tableRow 12 rows2 j = calcRow (facets 2 12) 2 12 j) 4 8 := by
  have h : checkRows 2 12 rows2 4 4 = true := by
    rw [checkRows, facets2_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows2_covered_8 :
    OnRows (fun j => tableRow 12 rows2 j = calcRow (facets 2 12) 2 12 j) 8 12 := by
  have h : checkRows 2 12 rows2 8 4 = true := by
    rw [checkRows, facets2_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows2_covered_12 :
    OnRows (fun j => tableRow 12 rows2 j = calcRow (facets 2 12) 2 12 j) 12 13 := by
  have h : checkRows 2 12 rows2 12 1 = true := by
    rw [checkRows, facets2_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows2_covered : OnRows (fun j => tableRow 12 rows2 j = calcRow (facets 2 12) 2 12 j) 0 13 :=
  (cover (cover rows2_covered_0
      rows2_covered_4)
    (cover rows2_covered_8
      rows2_covered_12))

private theorem count2_covered_0 :
    OnRows (fun j => checkRow 2 (tableRow 12 rows2) j = true) 0 4 := by
  have h : checkCounts 2 12 rows2 0 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count2_covered_4 :
    OnRows (fun j => checkRow 2 (tableRow 12 rows2) j = true) 4 8 := by
  have h : checkCounts 2 12 rows2 4 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count2_covered_8 :
    OnRows (fun j => checkRow 2 (tableRow 12 rows2) j = true) 8 12 := by
  have h : checkCounts 2 12 rows2 8 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count2_covered_12 :
    OnRows (fun j => checkRow 2 (tableRow 12 rows2) j = true) 12 13 := by
  have h : checkCounts 2 12 rows2 12 1 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count2_covered : OnRows (fun j => checkRow 2 (tableRow 12 rows2) j = true) 0 13 :=
  (cover (cover count2_covered_0
      count2_covered_4)
    (cover count2_covered_8
      count2_covered_12))

theorem base2 : BaseBound 2 12 :=
  baseBound_of_table (table := rows2)
    (fun j hj => rows2_covered j (by omega) (by omega))
    (fun j hj => count2_covered j (by omega) (by omega))

/-- Finite replay at radius 3. -/
private def dirs3 : List Point := [
  (0, 1), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1),
  (1, 2), (1, 3), (2, -3), (2, -1), (2, 1), (2, 3),
  (3, -2), (3, -1), (3, 1), (3, 2)
]
private theorem dirs3_eq : directions 3 = dirs3 := by
  decide +kernel

private def gens3 : List Point := [
  (0, 3), (1, -3), (1, -2), (3, -3), (3, 0), (3, 3),
  (1, 2), (1, 3), (2, -3), (2, -1), (2, 1), (2, 3),
  (3, -2), (3, -1), (3, 1), (3, 2)
]
private theorem gens3_eq : generators 3 = gens3 := by
  rw [generators, dirs3_eq]
  decide +kernel

private theorem facets3_0 : facetPair gens3 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 33⟩] := by decide +kernel
private theorem facets3_1 : facetPair gens3 (1, -3) =
    [⟨3, 1, 117⟩, ⟨-3, -1, -15⟩] := by decide +kernel
private theorem facets3_2 : facetPair gens3 (1, -2) =
    [⟨2, 1, 85⟩, ⟨-2, -1, -14⟩] := by decide +kernel
private theorem facets3_3 : facetPair gens3 (1, -1) =
    [⟨1, 1, 55⟩, ⟨-1, -1, -11⟩] := by decide +kernel
private theorem facets3_4 : facetPair gens3 (1, 0) =
    [⟨0, 1, 33⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets3_5 : facetPair gens3 (1, 1) =
    [⟨-1, 1, 22⟩, ⟨1, -1, 22⟩] := by decide +kernel
private theorem facets3_6 : facetPair gens3 (1, 2) =
    [⟨-2, 1, 19⟩, ⟨2, -1, 52⟩] := by decide +kernel
private theorem facets3_7 : facetPair gens3 (1, 3) =
    [⟨-3, 1, 18⟩, ⟨3, -1, 84⟩] := by decide +kernel
private theorem facets3_8 : facetPair gens3 (2, -3) =
    [⟨3, 2, 139⟩, ⟨-3, -2, -26⟩] := by decide +kernel
private theorem facets3_9 : facetPair gens3 (2, -1) =
    [⟨1, 2, 85⟩, ⟨-1, -2, -14⟩] := by decide +kernel
private theorem facets3_10 : facetPair gens3 (2, 1) =
    [⟨-1, 2, 52⟩, ⟨1, -2, 19⟩] := by decide +kernel
private theorem facets3_11 : facetPair gens3 (2, 3) =
    [⟨-3, 2, 40⟩, ⟨3, -2, 73⟩] := by decide +kernel
private theorem facets3_12 : facetPair gens3 (3, -2) =
    [⟨2, 3, 139⟩, ⟨-2, -3, -26⟩] := by decide +kernel
private theorem facets3_13 : facetPair gens3 (3, -1) =
    [⟨1, 3, 117⟩, ⟨-1, -3, -15⟩] := by decide +kernel
private theorem facets3_14 : facetPair gens3 (3, 1) =
    [⟨-1, 3, 84⟩, ⟨1, -3, 18⟩] := by decide +kernel
private theorem facets3_15 : facetPair gens3 (3, 2) =
    [⟨-2, 3, 73⟩, ⟨2, -3, 40⟩] := by decide +kernel

private def explicit3 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 33⟩,
  ⟨3, 1, 117⟩, ⟨-3, -1, -15⟩,
  ⟨2, 1, 85⟩, ⟨-2, -1, -14⟩,
  ⟨1, 1, 55⟩, ⟨-1, -1, -11⟩,
  ⟨0, 1, 33⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 22⟩, ⟨1, -1, 22⟩,
  ⟨-2, 1, 19⟩, ⟨2, -1, 52⟩,
  ⟨-3, 1, 18⟩, ⟨3, -1, 84⟩,
  ⟨3, 2, 139⟩, ⟨-3, -2, -26⟩,
  ⟨1, 2, 85⟩, ⟨-1, -2, -14⟩,
  ⟨-1, 2, 52⟩, ⟨1, -2, 19⟩,
  ⟨-3, 2, 40⟩, ⟨3, -2, 73⟩,
  ⟨2, 3, 139⟩, ⟨-2, -3, -26⟩,
  ⟨1, 3, 117⟩, ⟨-1, -3, -15⟩,
  ⟨-1, 3, 84⟩, ⟨1, -3, 18⟩,
  ⟨-2, 3, 73⟩, ⟨2, -3, 40⟩
] ++ boundingFacets 33

private theorem facets3_eq : facets 3 33 = explicit3 := by
  simp only [facets, explicit3, dirs3_eq, gens3_eq, dirs3,
    facets3_0, facets3_1, facets3_2, facets3_3, facets3_4, facets3_5, facets3_6,
    facets3_7, facets3_8, facets3_9, facets3_10, facets3_11, facets3_12, facets3_13,
    facets3_14, facets3_15,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows3_covered_0 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 0 4 := by
  have h : checkRows 3 33 rows3 0 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_4 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 4 8 := by
  have h : checkRows 3 33 rows3 4 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_8 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 8 12 := by
  have h : checkRows 3 33 rows3 8 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_12 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 12 16 := by
  have h : checkRows 3 33 rows3 12 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_16 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 16 20 := by
  have h : checkRows 3 33 rows3 16 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_20 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 20 24 := by
  have h : checkRows 3 33 rows3 20 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_24 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 24 28 := by
  have h : checkRows 3 33 rows3 24 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_28 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 28 32 := by
  have h : checkRows 3 33 rows3 28 4 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows3_covered_32 :
    OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 32 34 := by
  have h : checkRows 3 33 rows3 32 2 = true := by
    rw [checkRows, facets3_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows3_covered : OnRows (fun j => tableRow 33 rows3 j = calcRow (facets 3 33) 3 33 j) 0 34 :=
  (cover (cover (cover rows3_covered_0
        rows3_covered_4)
      (cover rows3_covered_8
        rows3_covered_12))
    (cover (cover rows3_covered_16
        rows3_covered_20)
      (cover rows3_covered_24
        (cover rows3_covered_28
          rows3_covered_32))))

private theorem count3_covered_0 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 0 4 := by
  have h : checkCounts 3 33 rows3 0 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_4 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 4 8 := by
  have h : checkCounts 3 33 rows3 4 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_8 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 8 12 := by
  have h : checkCounts 3 33 rows3 8 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_12 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 12 16 := by
  have h : checkCounts 3 33 rows3 12 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_16 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 16 20 := by
  have h : checkCounts 3 33 rows3 16 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_20 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 20 24 := by
  have h : checkCounts 3 33 rows3 20 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_24 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 24 28 := by
  have h : checkCounts 3 33 rows3 24 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_28 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 28 32 := by
  have h : checkCounts 3 33 rows3 28 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count3_covered_32 :
    OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 32 34 := by
  have h : checkCounts 3 33 rows3 32 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count3_covered : OnRows (fun j => checkRow 3 (tableRow 33 rows3) j = true) 0 34 :=
  (cover (cover (cover count3_covered_0
        count3_covered_4)
      (cover count3_covered_8
        count3_covered_12))
    (cover (cover count3_covered_16
        count3_covered_20)
      (cover count3_covered_24
        (cover count3_covered_28
          count3_covered_32))))

theorem base3 : BaseBound 3 33 :=
  baseBound_of_table (table := rows3)
    (fun j hj => rows3_covered j (by omega) (by omega))
    (fun j hj => count3_covered j (by omega) (by omega))

/-- Finite replay at radius 4. -/
private def dirs4 : List Point := [
  (0, 1), (1, -4), (1, -3), (1, -2), (1, -1), (1, 0),
  (1, 1), (1, 2), (1, 3), (1, 4), (2, -3), (2, -1),
  (2, 1), (2, 3), (3, -4), (3, -2), (3, -1), (3, 1),
  (3, 2), (3, 4), (4, -3), (4, -1), (4, 1), (4, 3)
]
private theorem dirs4_eq : directions 4 = dirs4 := by
  decide +kernel

private def gens4 : List Point := [
  (0, 4), (1, -4), (1, -3), (2, -4), (4, -4), (4, 0),
  (4, 4), (2, 4), (1, 3), (1, 4), (2, -3), (4, -2),
  (4, 2), (2, 3), (3, -4), (3, -2), (3, -1), (3, 1),
  (3, 2), (3, 4), (4, -3), (4, -1), (4, 1), (4, 3)
]
private theorem gens4_eq : generators 4 = gens4 := by
  rw [generators, dirs4_eq]
  decide +kernel

private theorem facets4_0 : facetPair gens4 (0, 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 66⟩] := by decide +kernel
private theorem facets4_1 : facetPair gens4 (1, -4) =
    [⟨4, 1, 299⟩, ⟨-4, -1, -31⟩] := by decide +kernel
private theorem facets4_2 : facetPair gens4 (1, -3) =
    [⟨3, 1, 234⟩, ⟨-3, -1, -30⟩] := by decide +kernel
private theorem facets4_3 : facetPair gens4 (1, -2) =
    [⟨2, 1, 170⟩, ⟨-2, -1, -28⟩] := by decide +kernel
private theorem facets4_4 : facetPair gens4 (1, -1) =
    [⟨1, 1, 110⟩, ⟨-1, -1, -22⟩] := by decide +kernel
private theorem facets4_5 : facetPair gens4 (1, 0) =
    [⟨0, 1, 66⟩, ⟨0, -1, 0⟩] := by decide +kernel
private theorem facets4_6 : facetPair gens4 (1, 1) =
    [⟨-1, 1, 44⟩, ⟨1, -1, 44⟩] := by decide +kernel
private theorem facets4_7 : facetPair gens4 (1, 2) =
    [⟨-2, 1, 38⟩, ⟨2, -1, 104⟩] := by decide +kernel
private theorem facets4_8 : facetPair gens4 (1, 3) =
    [⟨-3, 1, 36⟩, ⟨3, -1, 168⟩] := by decide +kernel
private theorem facets4_9 : facetPair gens4 (1, 4) =
    [⟨-4, 1, 35⟩, ⟨4, -1, 233⟩] := by decide +kernel
private theorem facets4_10 : facetPair gens4 (2, -3) =
    [⟨3, 2, 278⟩, ⟨-3, -2, -52⟩] := by decide +kernel
private theorem facets4_11 : facetPair gens4 (2, -1) =
    [⟨1, 2, 170⟩, ⟨-1, -2, -28⟩] := by decide +kernel
private theorem facets4_12 : facetPair gens4 (2, 1) =
    [⟨-1, 2, 104⟩, ⟨1, -2, 38⟩] := by decide +kernel
private theorem facets4_13 : facetPair gens4 (2, 3) =
    [⟨-3, 2, 80⟩, ⟨3, -2, 146⟩] := by decide +kernel
private theorem facets4_14 : facetPair gens4 (3, -4) =
    [⟨4, 3, 387⟩, ⟨-4, -3, -75⟩] := by decide +kernel
private theorem facets4_15 : facetPair gens4 (3, -2) =
    [⟨2, 3, 278⟩, ⟨-2, -3, -52⟩] := by decide +kernel
private theorem facets4_16 : facetPair gens4 (3, -1) =
    [⟨1, 3, 234⟩, ⟨-1, -3, -30⟩] := by decide +kernel
private theorem facets4_17 : facetPair gens4 (3, 1) =
    [⟨-1, 3, 168⟩, ⟨1, -3, 36⟩] := by decide +kernel
private theorem facets4_18 : facetPair gens4 (3, 2) =
    [⟨-2, 3, 146⟩, ⟨2, -3, 80⟩] := by decide +kernel
private theorem facets4_19 : facetPair gens4 (3, 4) =
    [⟨-4, 3, 123⟩, ⟨4, -3, 189⟩] := by decide +kernel
private theorem facets4_20 : facetPair gens4 (4, -3) =
    [⟨3, 4, 387⟩, ⟨-3, -4, -75⟩] := by decide +kernel
private theorem facets4_21 : facetPair gens4 (4, -1) =
    [⟨1, 4, 299⟩, ⟨-1, -4, -31⟩] := by decide +kernel
private theorem facets4_22 : facetPair gens4 (4, 1) =
    [⟨-1, 4, 233⟩, ⟨1, -4, 35⟩] := by decide +kernel
private theorem facets4_23 : facetPair gens4 (4, 3) =
    [⟨-3, 4, 189⟩, ⟨3, -4, 123⟩] := by decide +kernel

private def explicit4 : List Halfplane := [
  ⟨-1, 0, 0⟩, ⟨1, 0, 66⟩,
  ⟨4, 1, 299⟩, ⟨-4, -1, -31⟩,
  ⟨3, 1, 234⟩, ⟨-3, -1, -30⟩,
  ⟨2, 1, 170⟩, ⟨-2, -1, -28⟩,
  ⟨1, 1, 110⟩, ⟨-1, -1, -22⟩,
  ⟨0, 1, 66⟩, ⟨0, -1, 0⟩,
  ⟨-1, 1, 44⟩, ⟨1, -1, 44⟩,
  ⟨-2, 1, 38⟩, ⟨2, -1, 104⟩,
  ⟨-3, 1, 36⟩, ⟨3, -1, 168⟩,
  ⟨-4, 1, 35⟩, ⟨4, -1, 233⟩,
  ⟨3, 2, 278⟩, ⟨-3, -2, -52⟩,
  ⟨1, 2, 170⟩, ⟨-1, -2, -28⟩,
  ⟨-1, 2, 104⟩, ⟨1, -2, 38⟩,
  ⟨-3, 2, 80⟩, ⟨3, -2, 146⟩,
  ⟨4, 3, 387⟩, ⟨-4, -3, -75⟩,
  ⟨2, 3, 278⟩, ⟨-2, -3, -52⟩,
  ⟨1, 3, 234⟩, ⟨-1, -3, -30⟩,
  ⟨-1, 3, 168⟩, ⟨1, -3, 36⟩,
  ⟨-2, 3, 146⟩, ⟨2, -3, 80⟩,
  ⟨-4, 3, 123⟩, ⟨4, -3, 189⟩,
  ⟨3, 4, 387⟩, ⟨-3, -4, -75⟩,
  ⟨1, 4, 299⟩, ⟨-1, -4, -31⟩,
  ⟨-1, 4, 233⟩, ⟨1, -4, 35⟩,
  ⟨-3, 4, 189⟩, ⟨3, -4, 123⟩
] ++ boundingFacets 66

private theorem facets4_eq : facets 4 66 = explicit4 := by
  simp only [facets, explicit4, dirs4_eq, gens4_eq, dirs4,
    facets4_0, facets4_1, facets4_2, facets4_3, facets4_4, facets4_5, facets4_6,
    facets4_7, facets4_8, facets4_9, facets4_10, facets4_11, facets4_12, facets4_13,
    facets4_14, facets4_15, facets4_16, facets4_17, facets4_18, facets4_19, facets4_20,
    facets4_21, facets4_22, facets4_23,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]

private theorem rows4_covered_0 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 0 4 := by
  have h : checkRows 4 66 rows4 0 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_4 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 4 8 := by
  have h : checkRows 4 66 rows4 4 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_8 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 8 12 := by
  have h : checkRows 4 66 rows4 8 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_12 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 12 16 := by
  have h : checkRows 4 66 rows4 12 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_16 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 16 20 := by
  have h : checkRows 4 66 rows4 16 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_20 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 20 24 := by
  have h : checkRows 4 66 rows4 20 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_24 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 24 28 := by
  have h : checkRows 4 66 rows4 24 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_28 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 28 32 := by
  have h : checkRows 4 66 rows4 28 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_32 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 32 36 := by
  have h : checkRows 4 66 rows4 32 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_36 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 36 40 := by
  have h : checkRows 4 66 rows4 36 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_40 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 40 44 := by
  have h : checkRows 4 66 rows4 40 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_44 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 44 48 := by
  have h : checkRows 4 66 rows4 44 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_48 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 48 52 := by
  have h : checkRows 4 66 rows4 48 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_52 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 52 56 := by
  have h : checkRows 4 66 rows4 52 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_56 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 56 60 := by
  have h : checkRows 4 66 rows4 56 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_60 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 60 64 := by
  have h : checkRows 4 66 rows4 60 4 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr
private theorem rows4_covered_64 :
    OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 64 67 := by
  have h : checkRows 4 66 rows4 64 3 = true := by
    rw [checkRows, facets4_eq]
    decide +kernel
  exact fun _ hl hr => checkRows_at h hl hr

private theorem rows4_covered : OnRows (fun j => tableRow 66 rows4 j = calcRow (facets 4 66) 4 66 j) 0 67 :=
  (cover (cover (cover (cover rows4_covered_0
          rows4_covered_4)
        (cover rows4_covered_8
          rows4_covered_12))
      (cover (cover rows4_covered_16
          rows4_covered_20)
        (cover rows4_covered_24
          rows4_covered_28)))
    (cover (cover (cover rows4_covered_32
          rows4_covered_36)
        (cover rows4_covered_40
          rows4_covered_44))
      (cover (cover rows4_covered_48
          rows4_covered_52)
        (cover rows4_covered_56
          (cover rows4_covered_60
            rows4_covered_64)))))

private theorem count4_covered_0 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 0 4 := by
  have h : checkCounts 4 66 rows4 0 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_4 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 4 8 := by
  have h : checkCounts 4 66 rows4 4 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_8 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 8 12 := by
  have h : checkCounts 4 66 rows4 8 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_12 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 12 16 := by
  have h : checkCounts 4 66 rows4 12 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_16 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 16 20 := by
  have h : checkCounts 4 66 rows4 16 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_20 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 20 24 := by
  have h : checkCounts 4 66 rows4 20 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_24 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 24 28 := by
  have h : checkCounts 4 66 rows4 24 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_28 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 28 32 := by
  have h : checkCounts 4 66 rows4 28 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_32 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 32 36 := by
  have h : checkCounts 4 66 rows4 32 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_36 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 36 40 := by
  have h : checkCounts 4 66 rows4 36 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_40 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 40 44 := by
  have h : checkCounts 4 66 rows4 40 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_44 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 44 48 := by
  have h : checkCounts 4 66 rows4 44 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_48 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 48 52 := by
  have h : checkCounts 4 66 rows4 48 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_52 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 52 56 := by
  have h : checkCounts 4 66 rows4 52 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_56 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 56 60 := by
  have h : checkCounts 4 66 rows4 56 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_60 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 60 64 := by
  have h : checkCounts 4 66 rows4 60 4 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count4_covered_64 :
    OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 64 67 := by
  have h : checkCounts 4 66 rows4 64 3 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count4_covered : OnRows (fun j => checkRow 4 (tableRow 66 rows4) j = true) 0 67 :=
  (cover (cover (cover (cover count4_covered_0
          count4_covered_4)
        (cover count4_covered_8
          count4_covered_12))
      (cover (cover count4_covered_16
          count4_covered_20)
        (cover count4_covered_24
          count4_covered_28)))
    (cover (cover (cover count4_covered_32
          count4_covered_36)
        (cover count4_covered_40
          count4_covered_44))
      (cover (cover count4_covered_48
          count4_covered_52)
        (cover count4_covered_56
          (cover count4_covered_60
            count4_covered_64)))))

theorem base4 : BaseBound 4 66 :=
  baseBound_of_table (table := rows4)
    (fun j hj => rows4_covered j (by omega) (by omega))
    (fun j hj => count4_covered j (by omega) (by omega))

end MehrdadSixBases
