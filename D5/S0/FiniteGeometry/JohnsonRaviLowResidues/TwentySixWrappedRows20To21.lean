/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows20To21
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows20To21
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows20To21.check_20_0
   digest: Kernel checks for wrapped rows at caps 20 through 21. -/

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

theorem tail_20 : tailCheck 20 4 = true := by
  decide +kernel

theorem check_20_0 : factoredCheck 20 0 = true := by
  decide +kernel

theorem check_20_1 : factoredCheck 20 1 = true := by
  decide +kernel

theorem check_20_2 : factoredCheck 20 2 = true := by
  decide +kernel

theorem check_20_3 : factoredCheck 20 3 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open scoped BigOperators Classical

open private massFloors massFloor floorRow fastPartitions factoredCheck tailCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem tail_21 : tailCheck 21 6 = true := by
  decide +kernel

theorem check_21_0 : factoredCheck 21 0 = true := by
  decide +kernel

theorem check_21_1 : factoredCheck 21 1 = true := by
  decide +kernel

theorem check_21_2 : factoredCheck 21 2 = true := by
  decide +kernel

theorem check_21_3 : factoredCheck 21 3 = true := by
  decide +kernel

theorem check_21_4 : factoredCheck 21 4 = true := by
  decide +kernel

theorem check_21_5 : factoredCheck 21 5 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
