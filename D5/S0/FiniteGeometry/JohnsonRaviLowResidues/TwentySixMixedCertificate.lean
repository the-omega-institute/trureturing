/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete mixed-section certificate at loss cap twenty-five. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRowsSmall
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRowsTwentySeven
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRowsThirtyThree
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRowsThirtyNine
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtForty

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem checked_rows : (List.range 41).all (fun m => (occupancies m).all checkSize) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have h := List.mem_range.mp hm
  by_cases h26 : m ≤ 26
  · exact checked_0_through_26 m (Nat.zero_le _) h26
  by_cases h32 : m ≤ 32
  · exact checked_27_through_32 m (by omega) h32
  by_cases h38 : m ≤ 38
  · exact checked_33_through_38 m (by omega) h38
  by_cases h39 : m ≤ 39
  · exact checked_39_through_39 m (by omega) h39
  have hm40 : m = 40 := by omega
  simpa only [hm40] using checked_40

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
