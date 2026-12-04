/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Part3
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Part3
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Part3.tail_25
   digest: Kernel checks for wrapped rows at cap 25, part 3. -/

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

theorem tail_25 : tailCheck 25 18 = true := by
  decide +kernel

theorem check_25_4 : factoredCheck 25 4 = true := by
  decide +kernel

theorem check_25_5 : factoredCheck 25 5 = true := by
  decide +kernel

theorem check_25_6 : factoredCheck 25 6 = true := by
  decide +kernel

theorem check_25_7 : factoredCheck 25 7 = true := by
  decide +kernel

theorem check_25_8 : factoredCheck 25 8 = true := by
  decide +kernel

theorem check_25_9 : factoredCheck 25 9 = true := by
  decide +kernel

theorem check_25_10 : factoredCheck 25 10 = true := by
  decide +kernel

theorem check_25_11 : factoredCheck 25 11 = true := by
  decide +kernel

theorem check_25_12 : factoredCheck 25 12 = true := by
  decide +kernel

theorem check_25_13 : factoredCheck 25 13 = true := by
  decide +kernel

theorem check_25_14 : factoredCheck 25 14 = true := by
  decide +kernel

theorem check_25_15 : factoredCheck 25 15 = true := by
  decide +kernel

theorem check_25_16 : factoredCheck 25 16 = true := by
  decide +kernel

theorem check_25_17 : factoredCheck 25 17 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
