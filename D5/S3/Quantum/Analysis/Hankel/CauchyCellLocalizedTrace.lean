/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Trace of the Cauchy phase field under arbitrary measurable unit-cell localization. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open ContinuousLinearMap MeasureTheory Filter Real Set TraceClass InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

open D5.S3.Quantum.Analysis.Hankel

noncomputable section

local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

private def localized (s : Set ℝ) (hs : MeasurableSet s) (u : Cell 1) : Cell 1 :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp (s.indicator u)

private theorem localized_ae {s : Set ℝ} (hs : MeasurableSet s) (u : Cell 1) :
    (localized s hs u : ℝ → ℂ) =ᵐ[μ₁] s.indicator u :=
  MemLp.coeFn_toLp _

/-- Multiplication by the indicator of a measurable subset of the unit cell. -/
def localizeCell (s : Set ℝ) (hs : MeasurableSet s) : Cell 1 →L[ℂ] Cell 1 :=
  let L : Cell 1 →ₗ[ℂ] Cell 1 :=
    { toFun := localized s hs
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [localized_ae hs (u + v), localized_ae hs u, localized_ae hs v,
          Lp.coeFn_add u v, Lp.coeFn_add (localized s hs u) (localized s hs v)]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply, h₂, h₃]
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h₄]
          rfl
        · simp [hx]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [localized_ae hs (a • u), localized_ae hs u,
          Lp.coeFn_smul a u, Lp.coeFn_smul a (localized s hs u)]
          with x h₁ h₂ h₃ h₄
        by_cases hx : x ∈ s <;> simp [h₁, h₂, h₃, h₄, hx] }
  L.mkContinuous 1 (fun u => by
    change ‖localized s hs u‖ ≤ 1 * ‖u‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [localized_ae hs u] with x hx
    rw [hx, one_mul]
    by_cases h : x ∈ s <;> simp [h])

/-- The representative of the localization is the pointwise indicator a.e. -/
theorem localizeCell_ae {s : Set ℝ} (hs : MeasurableSet s) (u : Cell 1) :
    (localizeCell s hs u : ℝ → ℂ) =ᵐ[μ₁] s.indicator u :=
  localized_ae hs u

/-- Localizing any Cauchy plane wave pairs its rank-one projection with
the Lebesgue measure of the localization set in the unit cell. -/
private theorem unitCellProjection_pairing_localize {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    TraceClass.tracePairing (localizeCell s hs) (unitCellProjection t) =
      ((Measure.real μ₁ s : ℝ) : ℂ) := by
  rw [unitCellProjection_pairing, L2.inner_def]
  have heq : (∫ x, ⟪unitCellWave t x, (localizeCell s hs (unitCellWave t)) x⟫_ℂ ∂μ₁) =
      ∫ x, s.indicator (fun _ => (1 : ℂ)) x ∂μ₁ := by
    apply integral_congr_ae
    filter_upwards [localizeCell_ae hs (unitCellWave t), unitCellWave_ae t] with x hx hwave
    change (localizeCell s hs (unitCellWave t)) x = s.indicator (unitCellWave t) x at hx
    rw [hx]
    by_cases h : x ∈ s
    · simp only [indicator_of_mem h, inner_self_eq_norm_sq_to_K, hwave]
      rw [Complex.norm_exp_ofReal_mul_I]
      norm_num
    · simp [h]
  rw [heq, integral_indicator hs, setIntegral_const, Complex.real_smul, mul_one]

/-- The localized trace is the measure of the localization set times the scalar alias-mass imbalance. -/
theorem localized_trace_equalCellOscillation {b : ℝ} (hb : 0 < b) (φ : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    TraceClass.tracePairing (localizeCell s hs) (equalCellOscillation b φ) =
      ((aliasMass (2 * Real.pi) b φ : ℂ) - 1) * (Measure.real μ₁ s : ℂ) :=
  pairing_equalCellOscillation_eq hb φ _ _ (unitCellProjection_pairing_localize hs)

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
