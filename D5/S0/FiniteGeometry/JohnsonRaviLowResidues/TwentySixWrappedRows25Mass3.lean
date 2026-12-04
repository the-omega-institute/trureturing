/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass3
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass3
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Mass3.check_25_3
   digest: Factored wrapped row at cap 25, mass 3. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
import Batteries.Tactic.OpenPrivate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head16To24 : (List.range' 15 9).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head25To25 : (List.range' 24 1).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head26To26 : (List.range' 25 1).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head27To28 : (List.range' 26 2).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head29To33 : (List.range' 28 5).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked_25_3_Head34To40 : (List.range' 33 7).all (checkHead 25 3) = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private factoredCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

private def intervals_25_3 : List (Nat × Nat) := [(0, 15), (15, 9), (24, 1), (25, 1), (26, 2), (28, 5), (33, 7)]

private theorem coverage_25_3 :
    intervals_25_3.flatMap (fun (start, length) => List.range' start length) =
      List.range 40 := by
  decide +kernel

private theorem small_25_3 : (List.range' 0 15).all (checkHead 25 3) = true := by
  exact smallHeads_checked (Or.inr rfl) (by decide) (by decide +kernel)

theorem check_25_3 : factoredCheck 25 3 = true := by
  apply factoredCheck_of_heads (by decide +kernel) (by decide +kernel)
  apply checkHeads_of_intervals coverage_25_3
  simp only [intervals_25_3, List.all_cons, List.all_nil, Bool.true_and,
      small_25_3,
      checked_25_3_Head16To24,
      checked_25_3_Head25To25,
      checked_25_3_Head26To26,
      checked_25_3_Head27To28,
      checked_25_3_Head29To33,
      checked_25_3_Head34To40]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
