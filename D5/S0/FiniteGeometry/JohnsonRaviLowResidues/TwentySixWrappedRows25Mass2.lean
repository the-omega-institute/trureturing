/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass2
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass2.check_25_2
   digest: Factored wrapped row at cap 25, mass 2. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
import Batteries.Tactic.OpenPrivate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head16To24 : (List.range' 15 9).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head25To25 : (List.range' 24 1).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head26To26 : (List.range' 25 1).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head27To27 : (List.range' 26 1).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head28To29 : (List.range' 27 2).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head30To33 : (List.range' 29 4).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_2_Head34To40 : (List.range' 33 7).all (checkHead 25 2) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private factoredCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

private def intervals_25_2 : List (Nat × Nat) := [(0, 15), (15, 9), (24, 1), (25, 1), (26, 1), (27, 2), (29, 4), (33, 7)]

private theorem coverage_25_2 :
    intervals_25_2.flatMap (fun (start, length) => List.range' start length) =
      List.range 40 := by
  decide +kernel

private theorem small_25_2 : (List.range' 0 15).all (checkHead 25 2) = true := by
  exact smallHeads_checked (Or.inr rfl) (by decide) (by decide +kernel)

theorem check_25_2 : factoredCheck 25 2 = true := by
  apply factoredCheck_of_heads (by decide +kernel) (by decide +kernel)
  apply checkHeads_of_intervals coverage_25_2
  simp only [intervals_25_2, List.all_cons, List.all_nil, Bool.true_and,
      small_25_2,
      checked_25_2_Head16To24,
      checked_25_2_Head25To25,
      checked_25_2_Head26To26,
      checked_25_2_Head27To27,
      checked_25_2_Head28To29,
      checked_25_2_Head30To33,
      checked_25_2_Head34To40]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
