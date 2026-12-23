/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyThree
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyThree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate.checked_rows; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyThree.checked_33_through_38
   digest: Kernel checks for mixed-section indices 33 through 38. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
import Mathlib.Tactic.IntervalCases

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_33 : (occupancies 33).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_34 : (occupancies 34).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_35 : (occupancies 35).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_36 : (occupancies 36).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_37 : (occupancies 37).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_38 : (occupancies 38).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem checked_33_through_38 (m : Nat) (hlo : 33 ≤ m) (hhi : m ≤ 38) :
    (occupancies m).all checkSize = true := by
  interval_cases m
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
