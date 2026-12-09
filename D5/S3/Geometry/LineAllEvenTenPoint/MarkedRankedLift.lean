/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedRankedLift
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Marked Ranked Lift). -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedCertificateGeometry
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightSweep

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

private theorem mem_liftedFinset_iff (q : Fin 8 → QuotientPoint) (M : Fin 8) (H : Finset ℝ)
    (z : Fin 8 → ℝ) (p : LiftedPoint) :
    p ∈ liftedFinset q M H z ↔
      ∃ i, p.1 = q i ∧ if i = M then p.2 ∈ H else p.2 = z i := by
  change p ∈ (liftedFinset q M H z : Set LiftedPoint) ↔ _
  rw [coe_liftedFinset]
  rfl

private theorem rankedLift_image (q : Fin 8 → QuotientPoint) (M : Fin 8)
    (H : Finset ℝ) (z : Fin 8 → ℝ) (E : QuotientPoint ≃ₗ[ℝ] QuotientPoint)
    (σ : Fin 8 ≃ Fin 8) :
    (liftedFinset q M H z).image (E.prodCongr (LinearEquiv.refl ℝ ℝ)) =
      liftedFinset (fun i => E (q (σ i))) (σ.symm M) H (z ∘ σ) := by
  ext p
  simp only [Finset.mem_image, mem_liftedFinset_iff, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, Function.comp_apply]
  constructor
  · rintro ⟨r, ⟨i, hi, hh⟩, rfl⟩
    have he : σ.symm i = σ.symm M ↔ i = M := σ.symm.injective.eq_iff
    exact ⟨σ.symm i, by simp [hi], by simpa [he] using hh⟩
  · rintro ⟨i, hi, hh⟩
    have he : σ i = M ↔ i = σ.symm M := σ.eq_symm_apply.symm
    refine ⟨(q (σ i), p.2), ⟨σ i, rfl, ?_⟩, Prod.ext hi.symm rfl⟩
    simpa [he] using hh

/-- The ranked coordinates retain the actual marked lift and its projection parity. -/
theorem lineAllEven_rankedCoordinates {q : Fin 8 → QuotientPoint} {M : Fin 8}
    {H : Finset ℝ} {z : Fin 8 → ℝ} (E : QuotientPoint ≃ₗ[ℝ] QuotientPoint)
    (σ : Fin 8 ≃ Fin 8) (hLines : LineAllEven (liftedFinset q M H z)) :
    let x := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0
    let y := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0
    LineAllEven (liftedFinset (rankedPoints x y) (σ.symm M) H (z ∘ σ)) := by
  dsimp only
  have h := lineAllEven_image_linearEquiv hLines (E.prodCongr (LinearEquiv.refl ℝ ℝ))
  rw [rankedLift_image q M H z E σ] at h
  have hq :
      rankedPoints (fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0)
        (fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0) =
      fun i => E (q (σ i)) := by
    funext i
    simp [rankedPoints, i.isLt]
  simpa only [hq] using h

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.lineAllEven_rankedCoordinates
