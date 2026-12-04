/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part0
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part0
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part0.check_24_0
   digest: Factored wrapped row at cap 24, mass 0. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
import Batteries.Tactic.OpenPrivate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head16To22 : (List.range' 15 7).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head23To23 : (List.range' 22 1).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head24To24 : (List.range' 23 1).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head25To25 : (List.range' 24 1).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head26To26 : (List.range' 25 1).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head27To27 : (List.range' 26 1).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head28To29 : (List.range' 27 2).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head30To33 : (List.range' 29 4).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_0_Head34To40 : (List.range' 33 7).all (checkHead 24 0) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private factoredCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

private def intervals_24_0 : List (Nat × Nat) := [(0, 15), (15, 7), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 2), (29, 4), (33, 7)]

private theorem coverage_24_0 :
    intervals_24_0.flatMap (fun (start, length) => List.range' start length) =
      List.range 40 := by
  decide +kernel

private theorem small_24_0 : (List.range' 0 15).all (checkHead 24 0) = true := by
  exact smallHeads_checked (Or.inl rfl) (by decide) (by decide +kernel)

theorem check_24_0 : factoredCheck 24 0 = true := by
  apply factoredCheck_of_heads (by decide +kernel) (by decide +kernel)
  apply checkHeads_of_intervals coverage_24_0
  simp only [intervals_24_0, List.all_cons, List.all_nil, Bool.true_and,
      small_24_0,
      checked_24_0_Head16To22,
      checked_24_0_Head23To23,
      checked_24_0_Head24To24,
      checked_24_0_Head25To25,
      checked_24_0_Head26To26,
      checked_24_0_Head27To27,
      checked_24_0_Head28To29,
      checked_24_0_Head30To33,
      checked_24_0_Head34To40]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
