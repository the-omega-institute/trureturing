/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsTwentySeven
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsTwentySeven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate.checked_rows; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsTwentySeven.checked_27_through_32
   digest: Kernel checks for mixed-section indices 27 through 32. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
import Mathlib.Tactic.IntervalCases

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_27 : (occupancies 27).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_28 : (occupancies 28).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_29 : (occupancies 29).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_30 : (occupancies 30).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_31 : (occupancies 31).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked_32 : (occupancies 32).all checkSize = true := by
  decide +kernel
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem checked_27_through_32 (m : Nat) (hlo : 27 ≤ m) (hhi : m ≤ 32) :
    (occupancies m).all checkSize = true := by
  interval_cases m
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
