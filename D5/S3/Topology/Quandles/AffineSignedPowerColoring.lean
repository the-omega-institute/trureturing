/- GID: D5/S3/Topology/Quandles/AffineSignedPowerColoring
   generality: G
   mirror-B: D5/B/S3/Topology/Quandles/AffineSignedPowerColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Topology.Quandles.AffineClosedColoringSpectrum]
   utility: none
   digest: Signed Artin powers have the same fixed colorings as their absolute powers. -/
import D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

namespace D5.S3.Topology.Quandles.AffineSignedPowerColoring

open D5.S3.Topology.QuandleMarkovColoring
open D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable section

/-- The actual fixed colorings at a signed Artin power are those at its absolute power. -/
def closedColoringZpowEquiv (t : V ≃ₗ[K] V) (k : ℤ) :
    letI := affineQuandle t
    ClosedColorings V (generator ^ k) ≃ ClosedColorings V (generator ^ k.natAbs) := by
  letI := affineQuandle t
  apply (Equiv.refl (Fin 2 → V)).subtypeEquiv
  intro c
  change braidAction V 2 (generator ^ k) c = c ↔
    braidAction V 2 (generator ^ k.natAbs) c = c
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    rw [zpow_negSucc, map_inv]
    exact (braidAction V 2 (generator ^ (n + 1))).symm_apply_eq.trans eq_comm

variable [Finite K] [Module.Finite K V]

/-- Signed powers give the same actual count as their absolute powers, including zero. -/
theorem coloring_count_zpow (t : V ≃ₗ[K] V) (k : ℤ) :
    letI := affineQuandle t
    letI : Finite V := Module.finite_of_finite K
    coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩ =
      if k = 0 then Nat.card K ^ (2 * Module.finrank K V) else closedCount t k.natAbs := by
  letI := affineQuandle t
  letI : Finite V := Module.finite_of_finite K
  have hc : coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩ = closedCount t k.natAbs :=
    Nat.card_congr (closedColoringZpowEquiv t k)
  split_ifs with hk
  · subst k
    rw [hc, Int.natAbs_zero, coloring_count_eq]
    have hz : geometricSum t 0 = 0 := by simp [geometricSum]
    rw [hz, LinearMap.ker_zero, finrank_top, two_mul]
  · exact hc

end
end D5.S3.Topology.Quandles.AffineSignedPowerColoring
