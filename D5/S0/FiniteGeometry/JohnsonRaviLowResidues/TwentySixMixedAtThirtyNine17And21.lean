/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine17And21
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine17And21
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine.checked_39_through_39; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine17And21.checked_39_17_21
   digest: Masked replay for mixed occupancy (42, 17, 21). -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def requirements : List (Triple × Triple) :=
  [((21, 2, 2), (39, 30, 31)), ((21, 1, 3), (39, 28, 32)), ((21, 1, 3), (39, 28, 30)), ((21, 1,
  2), (39, 28, 31)), ((12, 7, 6), (39, 30, 30)), ((12, 7, 3), (39, 30, 30)), ((12, 6, 6), (39, 31,
  30)), ((12, 6, 6), (39, 30, 30)), ((12, 5, 6), (39, 30, 30)), ((12, 4, 6), (39, 30, 30)), ((20,
  4, 0), (40, 30, 30)), ((20, 3, 0), (40, 30, 30)), ((20, 2, 3), (40, 30, 30)), ((20, 2, 0), (40,
  30, 30)), ((20, 1, 4), (40, 28, 32)), ((20, 1, 3), (40, 28, 32)), ((20, 1, 3), (40, 28, 30)),
  ((20, 1, 2), (40, 28, 31)), ((19, 1, 3), (41, 28, 30)), ((19, 1, 2), (41, 28, 31)), ((18, 1, 3),
  (41, 28, 30)), ((10, 9, 6), (41, 28, 30)), ((9, 9, 6), (41, 28, 30)), ((15, 7, 3), (39, 30,
  30)), ((15, 6, 3), (39, 30, 30)), ((15, 5, 3), (39, 30, 30)), ((15, 5, 2), (39, 30, 31)), ((15,
  4, 6), (39, 30, 30)), ((15, 4, 3), (39, 31, 30)), ((10, 9, 6), (42, 28, 30)), ((9, 9, 6), (39,
  28, 30)), ((9, 9, 5), (39, 28, 32)), ((9, 8, 6), (39, 30, 30)), ((9, 7, 6), (39, 30, 30)), ((8,
  9, 6), (40, 28, 30)), ((8, 9, 5), (40, 28, 32)), ((8, 8, 6), (40, 30, 30)), ((8, 9, 6), (41, 28,
  30)), ((7, 9, 6), (41, 28, 30)), ((8, 9, 6), (42, 28, 30)), ((6, 9, 8), (39, 28, 33)), ((3, 9,
  12), (39, 28, 33))]

private def records : List MaskedRecord :=
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem requirements_eq :
    rowRequirements (42, 17, 21) = requirements := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem records_eq :
    axisRecords (42, 17, 21) requirements = records.map MaskedRecord.axes := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem axes_checked :
    records.all (MaskedRecord.check (42, 17, 21)) = true := by
  decide +kernel

theorem checked_39_17_21 : checkSize (42, 17, 21) = true :=
  checkSize_of_masked_records requirements_eq records_eq axes_checked

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
