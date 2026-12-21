/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/TwoPairsSector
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
private def sector4placement0 : List PlacedArc := [((0,1),2), ((1,0),2), ((2,3),0), ((3,2),0)]
private theorem sector4placement0_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [176] [70, 133, 259] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 3 7 12 13 1 12) (by decide +kernel)

private theorem sector4placement0_result : Excluded (placementChoices sector4placement0) := by
  have hc : placementChoices sector4placement0 = (pack [84, 98, 140, 161, 266, 273] [176] [70, 133, 259] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement0_excluded

private def sector4placement1 : List PlacedArc := [((0,1),2), ((1,0),2), ((2,3),0), ((3,2),1)]
private theorem sector4placement1_result : Excluded (placementChoices sector4placement1) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement2 : List PlacedArc := [((0,1),2), ((1,0),2), ((2,3),1), ((3,2),0)]
private theorem sector4placement2_result : Excluded (placementChoices sector4placement2) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement3 : List PlacedArc := [((0,1),2), ((1,0),2), ((2,3),1), ((3,2),1)]
private theorem sector4placement3_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [104] [70, 133, 259] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 9 3 10 11 13 2 11) (by decide +kernel)

private theorem sector4placement3_result : Excluded (placementChoices sector4placement3) := by
  have hc : placementChoices sector4placement3 = (pack [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [104] [70, 133, 259] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement3_excluded

private def sector4placement4 : List PlacedArc := [((0,1),2), ((1,0),3), ((2,3),0), ((3,2),0)]
private theorem sector4placement4_result : Excluded (placementChoices sector4placement4) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement5 : List PlacedArc := [((0,1),2), ((1,0),3), ((2,3),0), ((3,2),1)]
private theorem sector4placement5aa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [160, 272] [141] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 4 6 14 16 1 14) (by decide +kernel)

private theorem sector4placement5ab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [160, 272] [78, 99, 267] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.double 5 4 7 14 15 1 14) (.split 2 0 (.split 3 4 (.split 3 1 (.double 8 3 9 11 13 2 11) (.split 3 3 (.double 8 3 10 11 12 2 11) (.split 3 0 (.split 1 4 (.split 0 3 (.split 0 0 (.double 7 6 8 1 14 17 12) (.split 5 3 (.split 5 4 (.double 5 4 12 15 16 8 16) (.double 5 4 12 15 16 8 15)) (.double 7 6 12 1 14 17 14))) (.double 6 7 8 1 14 17 13)) (.split 0 3 (.split 0 0 (.double 7 6 8 1 14 17 13) (.split 5 3 (.split 5 4 (.double 5 4 12 15 16 8 16) (.double 5 4 12 15 16 8 15)) (.double 6 7 12 1 14 17 14))) (.double 6 7 8 1 14 17 12))) (.double 8 3 9 11 12 2 11)))) (.double 8 3 10 11 13 2 11)) (.double 5 4 6 14 15 1 14))) (by decide +kernel)

private theorem sector4placement5a_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [160, 272] [78, 99, 141, 267] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector4placement5aa_excluded sector4placement5ab_excluded

private theorem sector4placement5b_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [160, 272] [85] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 4 7 14 16 1 14) (by decide +kernel)

private theorem sector4placement5_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [160, 272] [78, 85, 99, 141, 267] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector4placement5a_excluded sector4placement5b_excluded

private theorem sector4placement5_result : Excluded (placementChoices sector4placement5) := by
  have hc : placementChoices sector4placement5 = (pack [84, 98, 140, 161, 266, 273] [160, 272] [78, 85, 99, 141, 267] [78, 85, 99, 141, 267] [160, 272] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement5_excluded

private def sector4placement6 : List PlacedArc := [((0,1),2), ((1,0),3), ((2,3),1), ((3,2),0)]
private theorem sector4placement6_result : Excluded (placementChoices sector4placement6) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement7 : List PlacedArc := [((0,1),2), ((1,0),3), ((2,3),1), ((3,2),1)]
private theorem sector4placement7_result : Excluded (placementChoices sector4placement7) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement8 : List PlacedArc := [((0,1),3), ((1,0),2), ((2,3),0), ((3,2),0)]
private theorem sector4placement8_result : Excluded (placementChoices sector4placement8) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement9 : List PlacedArc := [((0,1),3), ((1,0),2), ((2,3),0), ((3,2),1)]
private theorem sector4placement9_result : Excluded (placementChoices sector4placement9) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement10 : List PlacedArc := [((0,1),3), ((1,0),2), ((2,3),1), ((3,2),0)]
private theorem sector4placement10aa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [141] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 3 6 11 13 1 11) (by decide +kernel)

private theorem sector4placement10ab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [78, 99, 267] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 3 (.double 5 3 7 11 12 1 11) (.split 1 0 (.split 4 4 (.split 4 1 (.double 8 4 9 14 16 2 14) (.split 4 3 (.double 8 4 10 14 15 2 14) (.split 4 0 (.split 2 4 (.split 0 3 (.split 0 0 (.double 7 6 8 1 11 17 15) (.split 5 1 (.split 5 4 (.double 5 3 15 12 13 8 13) (.double 5 3 15 12 13 8 12)) (.double 7 6 11 1 11 17 15))) (.double 6 7 8 1 11 17 16)) (.split 0 3 (.split 0 0 (.double 7 6 8 1 11 17 16) (.split 5 1 (.split 5 4 (.double 5 3 15 12 13 8 13) (.double 5 3 15 12 13 8 12)) (.double 6 7 11 1 11 17 15))) (.double 6 7 8 1 11 17 15))) (.double 8 4 9 14 15 2 14)))) (.double 8 4 10 14 16 2 14)) (.double 5 3 6 11 12 1 11))) (by decide +kernel)

private theorem sector4placement10a_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [78, 99, 141, 267] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector4placement10aa_excluded sector4placement10ab_excluded

private theorem sector4placement10b_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [85] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 3 7 11 13 1 11) (by decide +kernel)

private theorem sector4placement10_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [78, 85, 99, 141, 267] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector4placement10a_excluded sector4placement10b_excluded

private theorem sector4placement10_result : Excluded (placementChoices sector4placement10) := by
  have hc : placementChoices sector4placement10 = (pack [84, 98, 140, 161, 266, 273] [78, 85, 99, 141, 267] [160, 272] [160, 272] [78, 85, 99, 141, 267] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement10_excluded

private def sector4placement11 : List PlacedArc := [((0,1),3), ((1,0),2), ((2,3),1), ((3,2),1)]
private theorem sector4placement11_result : Excluded (placementChoices sector4placement11) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement12 : List PlacedArc := [((0,1),3), ((1,0),3), ((2,3),0), ((3,2),0)]
private theorem sector4placement12_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [112, 168, 280] [134] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 4 7 15 16 1 15) (by decide +kernel)

private theorem sector4placement12_result : Excluded (placementChoices sector4placement12) := by
  have hc : placementChoices sector4placement12 = (pack [84, 98, 140, 161, 266, 273] [112, 168, 280] [134] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement12_excluded

private def sector4placement13 : List PlacedArc := [((0,1),3), ((1,0),3), ((2,3),0), ((3,2),1)]
private theorem sector4placement13_result : Excluded (placementChoices sector4placement13) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement14 : List PlacedArc := [((0,1),3), ((1,0),3), ((2,3),1), ((3,2),0)]
private theorem sector4placement14_result : Excluded (placementChoices sector4placement14) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector4placement15 : List PlacedArc := [((0,1),3), ((1,0),3), ((2,3),1), ((3,2),1)]
private theorem sector4placement15_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148, 162, 274] [112, 168, 280] [69] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 8 4 10 14 16 2 14) (by decide +kernel)

private theorem sector4placement15_result : Excluded (placementChoices sector4placement15) := by
  have hc : placementChoices sector4placement15 = (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148, 162, 274] [112, 168, 280] [69] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector4placement15_excluded

theorem sector4_excluded {p : List PlacedArc} (hp : p ∈ place (sector 4)) :
    Excluded (placementChoices p) := by
  have enum : place (sector 4) = [sector4placement0, sector4placement1, sector4placement2, sector4placement3, sector4placement4, sector4placement5, sector4placement6, sector4placement7, sector4placement8, sector4placement9, sector4placement10, sector4placement11, sector4placement12, sector4placement13, sector4placement14, sector4placement15] := by decide +kernel
  rw [enum] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sector4placement0_result
  · exact sector4placement1_result
  · exact sector4placement2_result
  · exact sector4placement3_result
  · exact sector4placement4_result
  · exact sector4placement5_result
  · exact sector4placement6_result
  · exact sector4placement7_result
  · exact sector4placement8_result
  · exact sector4placement9_result
  · exact sector4placement10_result
  · exact sector4placement11_result
  · exact sector4placement12_result
  · exact sector4placement13_result
  · exact sector4placement14_result
  · exact sector4placement15_result

end DegreeFour
