/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part3
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part3
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part3.tail_24
   digest: Kernel checks for wrapped rows at cap 24, part 3. -/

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

theorem tail_24 : tailCheck 24 14 = true := by
  decide +kernel

theorem check_24_4 : factoredCheck 24 4 = true := by
  decide +kernel

theorem check_24_5 : factoredCheck 24 5 = true := by
  decide +kernel

theorem check_24_6 : factoredCheck 24 6 = true := by
  decide +kernel

theorem check_24_7 : factoredCheck 24 7 = true := by
  decide +kernel

theorem check_24_8 : factoredCheck 24 8 = true := by
  decide +kernel

theorem check_24_9 : factoredCheck 24 9 = true := by
  decide +kernel

theorem check_24_10 : factoredCheck 24 10 = true := by
  decide +kernel

theorem check_24_11 : factoredCheck 24 11 = true := by
  decide +kernel

theorem check_24_12 : factoredCheck 24 12 = true := by
  decide +kernel

theorem check_24_13 : factoredCheck 24 13 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
