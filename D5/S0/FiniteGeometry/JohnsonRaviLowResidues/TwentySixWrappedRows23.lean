/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows23
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows23
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows23.check_23_0
   digest: Kernel checks for wrapped rows at caps 23. -/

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

theorem tail_23 : tailCheck 23 10 = true := by
  decide +kernel

theorem check_23_0 : factoredCheck 23 0 = true := by
  decide +kernel

theorem check_23_1 : factoredCheck 23 1 = true := by
  decide +kernel

theorem check_23_2 : factoredCheck 23 2 = true := by
  decide +kernel

theorem check_23_3 : factoredCheck 23 3 = true := by
  decide +kernel

theorem check_23_4 : factoredCheck 23 4 = true := by
  decide +kernel

theorem check_23_5 : factoredCheck 23 5 = true := by
  decide +kernel

theorem check_23_6 : factoredCheck 23 6 = true := by
  decide +kernel

theorem check_23_7 : factoredCheck 23 7 = true := by
  decide +kernel

theorem check_23_8 : factoredCheck 23 8 = true := by
  decide +kernel

theorem check_23_9 : factoredCheck 23 9 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
