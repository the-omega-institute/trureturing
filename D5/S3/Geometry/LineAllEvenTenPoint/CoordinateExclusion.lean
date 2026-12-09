/- GID: D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion
   generality: I
   mirror-B: D5/B/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: An affinely spanning ten-point subset of coordinate real three-space cannot be line-all-even. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Exclusion

open LineAllEven42059 LineAllEven42059.Sweep.RealSweep

/-!
# The ten-point endpoint for line-all-even sets

A direction is represented by a nonzero real vector. Quotienting by its span
counts exactly the parallel lines occupied by the set. The theorem excludes
an affinely spanning ten-point set in coordinate real three-space.
-/

namespace D5.S3.Geometry.LineAllEvenTenPoint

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
end D5.S3.Geometry.LineAllEvenTenPoint

#print axioms D5.S3.Geometry.LineAllEvenTenPoint.no_spanning_tenPoint_lineAllEven_fin3
