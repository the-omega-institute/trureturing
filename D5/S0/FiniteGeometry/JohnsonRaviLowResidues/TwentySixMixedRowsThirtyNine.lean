/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate.checked_rows; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine.checked_39_through_39
   digest: Kernel checks for mixed-section indices 39 through 39. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
import Mathlib.Tactic.IntervalCases

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_39 : (occupancies 39).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem checked_39_through_39 (m : Nat) (hlo : 39 ≤ m) (hhi : m ≤ 39) :
    (occupancies m).all checkSize = true := by
  interval_cases m
  · exact checked_39

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
