/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/FourSector
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.Checker

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private def sector3placement0 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,3),0), ((3,0),1)]
private theorem sector3placement0_result : Excluded (placementChoices sector3placement0) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement1 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,3),0), ((3,0),2)]
private theorem sector3placement1_result : Excluded (placementChoices sector3placement1) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement2 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,3),1), ((3,0),1)]
private theorem sector3placement2_result : Excluded (placementChoices sector3placement2) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement3 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,3),1), ((3,0),2)]
private theorem sector3placement3_result : Excluded (placementChoices sector3placement3) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement4 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,3),0), ((3,0),1)]
private theorem sector3placement4_result : Excluded (placementChoices sector3placement4) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement5 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,3),0), ((3,0),2)]
private theorem sector3placement5_result : Excluded (placementChoices sector3placement5) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector3placement6 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,3),1), ((3,0),1)]
private theorem sector3placement6_result : Excluded (placementChoices sector3placement6) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement7 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,3),1), ((3,0),2)]
private theorem sector3placement7_result : Excluded (placementChoices sector3placement7) :=
  verify_sound (cert := .empty 3) (by cbv)

private def sector3placement8 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,3),0), ((3,0),1)]
private theorem sector3placement8_result : Excluded (placementChoices sector3placement8) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement9 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,3),0), ((3,0),2)]
private theorem sector3placement9_result : Excluded (placementChoices sector3placement9) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement10 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,3),1), ((3,0),1)]
private theorem sector3placement10_result : Excluded (placementChoices sector3placement10) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement11 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,3),1), ((3,0),2)]
private theorem sector3placement11_result : Excluded (placementChoices sector3placement11) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement12 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,3),0), ((3,0),1)]
private theorem sector3placement12_result : Excluded (placementChoices sector3placement12) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement13 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,3),0), ((3,0),2)]
private theorem sector3placement13_result : Excluded (placementChoices sector3placement13) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector3placement14 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,3),1), ((3,0),1)]
private theorem sector3placement14_result : Excluded (placementChoices sector3placement14) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector3placement15 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,3),1), ((3,0),2)]
private theorem sector3placement15_result : Excluded (placementChoices sector3placement15) :=
  verify_sound (cert := .empty 1) (by cbv)

theorem sector3_excluded {p : List PlacedArc} (hp : p ∈ place (sector 3)) :
    Excluded (placementChoices p) := by
  have enum : place (sector 3) = [sector3placement0, sector3placement1, sector3placement2, sector3placement3, sector3placement4, sector3placement5, sector3placement6, sector3placement7, sector3placement8, sector3placement9, sector3placement10, sector3placement11, sector3placement12, sector3placement13, sector3placement14, sector3placement15] := by decide +kernel
  rw [enum] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sector3placement0_result
  · exact sector3placement1_result
  · exact sector3placement2_result
  · exact sector3placement3_result
  · exact sector3placement4_result
  · exact sector3placement5_result
  · exact sector3placement6_result
  · exact sector3placement7_result
  · exact sector3placement8_result
  · exact sector3placement9_result
  · exact sector3placement10_result
  · exact sector3placement11_result
  · exact sector3placement12_result
  · exact sector3placement13_result
  · exact sector3placement14_result
  · exact sector3placement15_result

end DegreeFour
