/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Exclusion
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion.no_spanning_tenPoint_lineAllEven_fin3; premises=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate
   digest: Apply exact sweep coverage and determinant certificates to the product model of real three-space. -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightWithoutFour
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedRankedLift
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.Binding
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.Binding
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Binding
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Binding

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

set_option maxHeartbeats 100000
attribute [local irreducible] markedEightSchedulesWithoutFourAt checkCertificate realSchedule

/-- Every filtered path with the mark in the first four ranks has a checked certificate. -/
theorem markedEightSchedule_has_checked_certificate {mark : ℕ} {s : Schedule}
    (hMark : mark < 4)
    (h : (mark, s) ∈ markedEightSchedulesWithoutFour) :
    ∃ c, checkCertificate mark s c = true := by
  change (mark, s) ∈ (List.range 8).flatMap
    (fun m => (markedEightSchedulesWithoutFourAt m).map (m, ·)) at h
  obtain ⟨m, _, hmap⟩ := List.mem_flatMap.mp h
  obtain ⟨t, ht, hmt⟩ := List.mem_map.mp hmap
  have hmark : m = mark := congrArg Prod.fst hmt
  have hpath : t = s := congrArg Prod.snd hmt
  subst m
  subst t
  have hcases : mark = 0 ∨ mark = 1 ∨ mark = 2 ∨ mark = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact MarkedDeterminantCertificates0.member_checked ht
  · exact MarkedDeterminantCertificates1.member_checked ht
  · exact MarkedDeterminantCertificates2.member_checked ht
  · exact MarkedDeterminantCertificates3.member_checked ht

/-- An affinely spanning ten-point set in real three-space has a direction
with an odd number of occupied parallel lines. -/
theorem no_spanning_tenPoint_lineAllEven {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤) :
    ¬ LineAllEven S := by
  intro hLines
  obtain ⟨T, q, M, H, z, E, σ, hq, hH, hImage, hSpan', hLines', hMark, hx, hm⟩ :=
    tenPoint_exists_markedEightScheduleWithoutFour hCard hSpan hLines
  obtain ⟨c, hc⟩ := markedEightSchedule_has_checked_certificate hMark hm
  let x (i : ℕ) := if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0
  let y (i : ℕ) := if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0
  exact checked_certificate_impossible (x := x) (y := y) (z := z ∘ σ)
    hx rfl rfl hH (lineAllEven_rankedCoordinates E σ hLines') hc

end
end LineAllEven42059.Sweep.RealSweep
