/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtForty
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtForty
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate.checked_rows; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtForty.checked_40
   digest: Coverage of all mixed-section occupancies at index forty. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyData1
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyData2
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyData3
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyData4

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock01 : List Triple :=
  [(41, 16, 16), (41, 16, 17), (41, 16, 18), (41, 16, 19), (41, 16, 20), (41, 16, 21)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_01 : occupancyBlock01.filter quick = [(41, 16, 16), (41, 16, 17), (41, 16, 18), (41, 16, 19), (41, 16, 20)] := by
  decide +kernel

private theorem checked_block01 : occupancyBlock01.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_01]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_40_16_16, checked_40_16_17, checked_40_16_18, checked_40_16_19, checked_40_16_20]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock02 : List Triple :=
  [(41, 16, 22), (41, 16, 23), (41, 16, 24), (41, 16, 25), (41, 16, 26), (41, 16, 27)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_02 : occupancyBlock02.filter quick = [] := by
  decide +kernel

private theorem checked_block02 : occupancyBlock02.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_02]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock03 : List Triple :=
  [(41, 16, 28), (41, 16, 29), (41, 17, 17), (41, 17, 18), (41, 17, 19), (41, 17, 20)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_03 : occupancyBlock03.filter quick = [(41, 17, 17), (41, 17, 18), (41, 17, 19), (41, 17, 20)] := by
  decide +kernel

private theorem checked_block03 : occupancyBlock03.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_03]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_40_17_17, checked_40_17_18, checked_40_17_19, checked_40_17_20]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock04 : List Triple :=
  [(41, 17, 21), (41, 17, 22), (41, 17, 23), (41, 17, 24), (41, 17, 25), (41, 17, 26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_04 : occupancyBlock04.filter quick = [] := by
  decide +kernel

private theorem checked_block04 : occupancyBlock04.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_04]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock05 : List Triple :=
  [(41, 17, 27), (41, 17, 28), (41, 17, 29), (41, 18, 18), (41, 18, 19), (41, 18, 20)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_05 : occupancyBlock05.filter quick = [(41, 18, 18), (41, 18, 19), (41, 18, 20)] := by
  decide +kernel

private theorem checked_block05 : occupancyBlock05.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_05]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_40_18_18, checked_40_18_19, checked_40_18_20]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock06 : List Triple :=
  [(41, 18, 21), (41, 18, 22), (41, 18, 23), (41, 18, 24), (41, 18, 25), (41, 18, 26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_06 : occupancyBlock06.filter quick = [(41, 18, 21)] := by
  decide +kernel

private theorem checked_block06 : occupancyBlock06.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_06]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_40_18_21]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock07 : List Triple :=
  [(41, 18, 27), (41, 18, 28), (41, 18, 29), (41, 18, 30), (41, 19, 19), (41, 19, 20)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_07 : occupancyBlock07.filter quick = [(41, 19, 19)] := by
  decide +kernel

private theorem checked_block07 : occupancyBlock07.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_07]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_40_19_19]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock08 : List Triple :=
  [(41, 19, 21), (41, 19, 22), (41, 19, 23), (41, 19, 24), (41, 19, 25), (41, 19, 26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_08 : occupancyBlock08.filter quick = [] := by
  decide +kernel

private theorem checked_block08 : occupancyBlock08.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_08]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock09 : List Triple :=
  [(41, 19, 27), (41, 19, 28), (41, 20, 20), (41, 20, 21), (41, 20, 24), (41, 20, 25)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_09 : occupancyBlock09.filter quick = [] := by
  decide +kernel

private theorem checked_block09 : occupancyBlock09.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_09]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock10 : List Triple :=
  [(41, 20, 26), (41, 20, 27), (41, 20, 28), (41, 21, 21), (41, 21, 24), (41, 21, 25)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_10 : occupancyBlock10.filter quick = [] := by
  decide +kernel

private theorem checked_block10 : occupancyBlock10.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_10]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock11 : List Triple :=
  [(41, 21, 26), (41, 21, 27), (41, 21, 28), (41, 22, 26), (41, 22, 27), (41, 23, 26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_11 : occupancyBlock11.filter quick = [] := by
  decide +kernel

private theorem checked_block11 : occupancyBlock11.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_11]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock12 : List Triple :=
  [(41, 23, 27), (41, 24, 24), (41, 24, 25), (41, 24, 26), (41, 24, 27), (41, 24, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_12 : occupancyBlock12.filter quick = [] := by
  decide +kernel

private theorem checked_block12 : occupancyBlock12.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_12]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock13 : List Triple :=
  [(41, 25, 25), (41, 25, 26), (41, 25, 27), (41, 25, 28), (41, 26, 26), (41, 26, 27)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_13 : occupancyBlock13.filter quick = [] := by
  decide +kernel

private theorem checked_block13 : occupancyBlock13.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_13]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock14 : List Triple :=
  [(41, 26, 28), (41, 27, 27), (41, 27, 28), (41, 27, 29), (41, 27, 30), (41, 28, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_14 : occupancyBlock14.filter quick = [] := by
  decide +kernel

private theorem checked_block14 : occupancyBlock14.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_14]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def blocks : List (List Triple) :=
  [occupancyBlock01, occupancyBlock02, occupancyBlock03, occupancyBlock04, occupancyBlock05, occupancyBlock06, occupancyBlock07, occupancyBlock08, occupancyBlock09, occupancyBlock10, occupancyBlock11, occupancyBlock12, occupancyBlock13, occupancyBlock14]

private theorem coverage : blocks.flatten = occupancies 40 := by
  decide +kernel

theorem checked_40 : (occupancies 40).all checkSize = true := by
  rw [← coverage, List.all_flatten]
  simp only [blocks, List.all_cons, List.all_nil, Bool.true_and, checked_block01, checked_block02, checked_block03, checked_block04, checked_block05, checked_block06, checked_block07, checked_block08, checked_block09, checked_block10, checked_block11, checked_block12, checked_block13, checked_block14]


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
