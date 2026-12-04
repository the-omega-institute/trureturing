/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows22
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows22
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows22.check_22_0
   digest: Kernel checks for wrapped rows at caps 22. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open scoped BigOperators Classical

open private massFloors massFloor floorRow fastPartitions factoredCheck tailCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem tail_22 : tailCheck 22 8 = true := by
  decide +kernel

theorem check_22_0 : factoredCheck 22 0 = true := by
  decide +kernel

theorem check_22_1 : factoredCheck 22 1 = true := by
  decide +kernel

theorem check_22_2 : factoredCheck 22 2 = true := by
  decide +kernel

theorem check_22_3 : factoredCheck 22 3 = true := by
  decide +kernel

theorem check_22_4 : factoredCheck 22 4 = true := by
  decide +kernel

theorem check_22_5 : factoredCheck 22 5 = true := by
  decide +kernel

theorem check_22_6 : factoredCheck 22 6 = true := by
  decide +kernel

theorem check_22_7 : factoredCheck 22 7 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
