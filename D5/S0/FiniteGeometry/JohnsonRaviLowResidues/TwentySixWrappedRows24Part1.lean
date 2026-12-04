/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part1
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part1
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part1.check_24_1
   digest: Factored wrapped row at cap 24, mass 1. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
import Batteries.Tactic.OpenPrivate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_1_Head16To24 : (List.range' 15 9).all (checkHead 24 1) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_1_Head25To26 : (List.range' 24 2).all (checkHead 24 1) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_1_Head27To29 : (List.range' 26 3).all (checkHead 24 1) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_1_Head30To34 : (List.range' 29 5).all (checkHead 24 1) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_24_1_Head35To40 : (List.range' 34 6).all (checkHead 24 1) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private factoredCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

private def intervals_24_1 : List (Nat × Nat) := [(0, 15), (15, 9), (24, 2), (26, 3), (29, 5), (34, 6)]

private theorem coverage_24_1 :
    intervals_24_1.flatMap (fun (start, length) => List.range' start length) =
      List.range 40 := by
  decide +kernel

private theorem small_24_1 : (List.range' 0 15).all (checkHead 24 1) = true := by
  exact smallHeads_checked (Or.inl rfl) (by decide) (by decide +kernel)

theorem check_24_1 : factoredCheck 24 1 = true := by
  apply factoredCheck_of_heads (by decide +kernel) (by decide +kernel)
  apply checkHeads_of_intervals coverage_24_1
  simp only [intervals_24_1, List.all_cons, List.all_nil, Bool.true_and,
      small_24_1,
      checked_24_1_Head16To24,
      checked_24_1_Head25To26,
      checked_24_1_Head27To29,
      checked_24_1_Head30To34,
      checked_24_1_Head35To40]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
