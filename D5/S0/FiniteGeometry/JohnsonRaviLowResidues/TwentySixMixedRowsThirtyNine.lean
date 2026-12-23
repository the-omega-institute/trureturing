/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate.checked_rows; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine.checked_39_through_39
   digest: Kernel checks for mixed-section index thirty-nine. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine17And17
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine17And18
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine17And19
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine17And20
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine17And21
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine18And18
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine18And19
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine18And20
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine18And21
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine19And19
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtThirtyNine19And20
import Mathlib.Tactic.IntervalCases

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def occupancyBlock01 : List Triple :=
  [(42, 17, 17), (42, 17, 18), (42, 17, 19), (42, 17, 20), (42, 17, 21), (42, 17, 22)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_01 :
    occupancyBlock01.filter quick = [(42, 17, 17), (42, 17, 18), (42, 17, 19), (42, 17, 20), (42, 17, 21)] := by
  decide +kernel

private theorem checked_block01 : occupancyBlock01.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_01]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_39_17_17, checked_39_17_18, checked_39_17_19, checked_39_17_20, checked_39_17_21]

private def occupancyBlock02 : List Triple :=
  [(42, 17, 23), (42, 17, 24), (42, 17, 25), (42, 17, 26), (42, 17, 27), (42, 17, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_02 :
    occupancyBlock02.filter quick = [] := by
  decide +kernel

private theorem checked_block02 : occupancyBlock02.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_02]
  rfl

private def occupancyBlock03 : List Triple :=
  [(42, 17, 29), (42, 17, 30), (42, 18, 18), (42, 18, 19), (42, 18, 20), (42, 18, 21)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_03 :
    occupancyBlock03.filter quick = [(42, 18, 18), (42, 18, 19), (42, 18, 20), (42, 18, 21)] := by
  decide +kernel

private theorem checked_block03 : occupancyBlock03.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_03]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_39_18_18, checked_39_18_19, checked_39_18_20, checked_39_18_21]

private def occupancyBlock04 : List Triple :=
  [(42, 18, 22), (42, 18, 23), (42, 18, 24), (42, 18, 25), (42, 18, 26), (42, 18, 27)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_04 :
    occupancyBlock04.filter quick = [] := by
  decide +kernel

private theorem checked_block04 : occupancyBlock04.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_04]
  rfl

private def occupancyBlock05 : List Triple :=
  [(42, 18, 28), (42, 18, 29), (42, 18, 30), (42, 19, 19), (42, 19, 20), (42, 19, 21)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_05 :
    occupancyBlock05.filter quick = [(42, 19, 19), (42, 19, 20)] := by
  decide +kernel

private theorem checked_block05 : occupancyBlock05.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_05]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked_39_19_19, checked_39_19_20]

private def occupancyBlock06 : List Triple :=
  [(42, 19, 22), (42, 19, 23), (42, 19, 24), (42, 19, 25), (42, 19, 26), (42, 19, 27)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_06 :
    occupancyBlock06.filter quick = [] := by
  decide +kernel

private theorem checked_block06 : occupancyBlock06.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_06]
  rfl

private def occupancyBlock07 : List Triple :=
  [(42, 19, 28), (42, 19, 29), (42, 20, 20), (42, 20, 21), (42, 20, 22), (42, 20, 23)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_07 :
    occupancyBlock07.filter quick = [] := by
  decide +kernel

private theorem checked_block07 : occupancyBlock07.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_07]
  rfl

private def occupancyBlock08 : List Triple :=
  [(42, 20, 24), (42, 20, 25), (42, 20, 26), (42, 20, 27), (42, 20, 28), (42, 21, 21)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_08 :
    occupancyBlock08.filter quick = [] := by
  decide +kernel

private theorem checked_block08 : occupancyBlock08.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_08]
  rfl

private def occupancyBlock09 : List Triple :=
  [(42, 21, 22), (42, 21, 23), (42, 21, 24), (42, 21, 25), (42, 21, 26), (42, 21, 27)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_09 :
    occupancyBlock09.filter quick = [] := by
  decide +kernel

private theorem checked_block09 : occupancyBlock09.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_09]
  rfl

private def occupancyBlock10 : List Triple :=
  [(42, 21, 28), (42, 22, 24), (42, 22, 25), (42, 22, 26), (42, 22, 27), (42, 22, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_10 :
    occupancyBlock10.filter quick = [] := by
  decide +kernel

private theorem checked_block10 : occupancyBlock10.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_10]
  rfl

private def occupancyBlock11 : List Triple :=
  [(42, 23, 24), (42, 23, 25), (42, 23, 26), (42, 23, 27), (42, 23, 28), (42, 24, 24)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_11 :
    occupancyBlock11.filter quick = [] := by
  decide +kernel

private theorem checked_block11 : occupancyBlock11.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_11]
  rfl

private def occupancyBlock12 : List Triple :=
  [(42, 24, 25), (42, 24, 26), (42, 24, 27), (42, 24, 28), (42, 25, 25), (42, 25, 26)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_12 :
    occupancyBlock12.filter quick = [] := by
  decide +kernel

private theorem checked_block12 : occupancyBlock12.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_12]
  rfl

private def occupancyBlock13 : List Triple :=
  [(42, 25, 27), (42, 25, 28), (42, 26, 26), (42, 26, 27), (42, 26, 28), (42, 26, 29)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_13 :
    occupancyBlock13.filter quick = [] := by
  decide +kernel

private theorem checked_block13 : occupancyBlock13.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_13]
  rfl

private def occupancyBlock14 : List Triple :=
  [(42, 27, 27), (42, 27, 28), (42, 27, 29), (42, 27, 30), (42, 28, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem relevant_14 :
    occupancyBlock14.filter quick = [] := by
  decide +kernel

private theorem checked_block14 : occupancyBlock14.all checkSize = true := by
  apply checkSizes_of_filter
  rw [relevant_14]
  rfl

private def blocks : List (List Triple) :=
  [occupancyBlock01, occupancyBlock02, occupancyBlock03, occupancyBlock04, occupancyBlock05,
  occupancyBlock06, occupancyBlock07, occupancyBlock08, occupancyBlock09, occupancyBlock10,
  occupancyBlock11, occupancyBlock12, occupancyBlock13, occupancyBlock14]

private theorem coverage : blocks.flatten = occupancies 39 := by
  decide +kernel

private theorem checked_39 : (occupancies 39).all checkSize = true := by
  rw [← coverage, List.all_flatten]
  simp only [blocks, List.all_cons, List.all_nil, Bool.true_and,
    checked_block01, checked_block02, checked_block03, checked_block04,
    checked_block05, checked_block06, checked_block07, checked_block08,
    checked_block09, checked_block10, checked_block11, checked_block12,
    checked_block13, checked_block14]

theorem checked_39_through_39 (m : Nat) (hlo : 39 ≤ m) (hhi : m ≤ 39) :
    (occupancies m).all checkSize = true := by
  interval_cases m
  · exact checked_39

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
