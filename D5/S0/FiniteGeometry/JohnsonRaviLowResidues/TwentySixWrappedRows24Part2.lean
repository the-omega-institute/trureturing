/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part2
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part2.check_24_2
   digest: Kernel checks for wrapped rows at cap 24, part 2. -/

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

theorem check_24_2 : factoredCheck 24 2 = true := by
  decide +kernel

theorem check_24_3 : factoredCheck 24 3 = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
