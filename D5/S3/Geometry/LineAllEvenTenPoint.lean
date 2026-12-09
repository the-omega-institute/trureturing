import D5.S3.Geometry.LineAllEvenTenPoint.Exclusion

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

/-- The ten-point exclusion in the coordinate model of real three-space. -/
theorem no_spanning_tenPoint_lineAllEven_fin3 {S : Finset (Fin 3 → ℝ)}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set (Fin 3 → ℝ)) = ⊤) :
    ¬ LineAllEven S := by
  intro hLines
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] LiftedPoint := LinearEquiv.ofFinrankEq (Fin 3 → ℝ) LiftedPoint (by
    simp [LiftedPoint, QuotientPoint, Module.finrank_prod])
  have hCard' : (S.image e).card = 10 :=
    (Finset.card_image_of_injective S e.injective).trans hCard
  have hSpan' : affineSpan ℝ (S.image e : Set LiftedPoint) = ⊤ := by
    rw [Finset.coe_image]
    change affineSpan ℝ (e.toAffineEquiv.toAffineMap '' (S : Set (Fin 3 → ℝ))) = ⊤
    rw [← AffineSubspace.map_span, hSpan, AffineMap.map_top_of_surjective e.toAffineEquiv.toAffineMap e.surjective]
  exact no_spanning_tenPoint_lineAllEven hCard' hSpan' (lineAllEven_image_linearEquiv hLines e)

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.no_spanning_tenPoint_lineAllEven_fin3
