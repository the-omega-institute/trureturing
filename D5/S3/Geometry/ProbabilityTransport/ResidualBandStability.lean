/- GID: D5/S3/Geometry/ProbabilityTransport/ResidualBandStability
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ResidualBandStability
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Reciprocal-weighted error budgets preserving a chosen signed-residual band minimizer. -/

import D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing

/-! # Stability of an oriented residual minimum

The two weighted tails determine a linear growth bound on each available side of
a candidate threshold. This bound absorbs an arbitrary integrable density error
with a controlled reciprocal norm. A perturbation carried by the closed upper ray
realizes each extremal affine slope and proves sharpness when that ray has mass.
-/

namespace CostTransport.ResidualBandStability

open MeasureTheory Set
open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.InfiniteReciprocalSurvival (weighted bounded_first_moment)
open CostTransport.SignedResidualTailCheck (reciprocal_integrable)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)
open CostTransport.StopLossBandCrossing
  (band_sufficient oriented_band_formula band_minimizer_iff_tail)

open scoped ENNReal

private theorem error_lipschitz (Q : Measure ℝ) (e : ℝ → ℝ) (he : Integrable e Q)
    {c x y : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |correction Q e x - correction Q e y| ≤
      |x - y| * ∫ w, |e w / w| ∂Q := by
  have hpos := hQ.mono fun _ hw => hc.trans_le hw
  have hX := weighted_kernel_integrable Q e he hpos hx
  have hY := weighted_kernel_integrable Q e he hpos hy
  have hE := reciprocal_integrable Q e he hc hQ
  unfold correction
  rw [← integral_sub hX hY]
  calc
    _ ≤ ∫ w, |e w * max (1 - x / w) 0 - e w * max (1 - y / w) 0| ∂Q := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (f := fun w => e w * max (1 - x / w) 0 - e w * max (1 - y / w) 0))
    _ ≤ ∫ w, |x - y| * |e w / w| ∂Q := by
      refine integral_mono_ae (hX.sub hY).abs (hE.abs.const_mul _) ?_
      filter_upwards [hpos] with w hw
      have hs := abs_max_sub_max_le_abs (1 - x / w) (1 - y / w) (0 : ℝ)
      have hid : 1 - x / w - (1 - y / w) = -((x - y) / w) := by ring
      rw [hid, abs_neg, abs_div, abs_of_pos hw] at hs
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hw]
      calc
        _ ≤ |e w| * (|x - y| / w) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = |x - y| * (|e w| / w) := by ring
    _ = _ := integral_const_mul _ _

private theorem tilted_growth (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {l r b q ρ : ℝ} (hq : q ∈ Icc l r)
    (hρ : 0 ≤ ρ)
    (hR : q = r ∨ μ.real (Ioi q) + ρ ≤ b)
    (hL : q = l ∨ b + ρ ≤ μ.real (Ici q)) :
    ∀ t ∈ Icc l r,
      (μ.stopLoss q + b*q) + ρ * |t - q| ≤ μ.stopLoss t + b*t := by
  have hLow : IsMinOn (fun t => μ.stopLoss t + (b - ρ)*t) (Icc l r) q :=
    band_sufficient μ hm hq ⟨hR.imp_right (fun h => by linarith),
      hL.imp_right (fun h => by linarith)⟩
  have hHigh : IsMinOn (fun t => μ.stopLoss t + (b + ρ)*t) (Icc l r) q :=
    band_sufficient μ hm hq ⟨hR.imp_right (fun h => by linarith), hL⟩
  intro t ht
  rcases le_total q t with h | h
  · have hv : μ.stopLoss q + (b - ρ) * q ≤ μ.stopLoss t + (b - ρ) * t := hLow ht
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have hv : μ.stopLoss q + (b + ρ) * q ≤ μ.stopLoss t + (b + ρ) * t := hHigh ht
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

/-- A finite carrier with upper-ray mass realizes any signed reciprocal integral on that ray. -/
theorem realize_upper_tilt (Q : Measure ℝ) [IsFiniteMeasure Q] {c r : ℝ}
    (hc : 0 < c) (hr : c ≤ r) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hMass : 0 < Q (Ici r)) (a : ℝ) :
    ∃ e : ℝ → ℝ, Integrable e Q ∧ (∀ w < r, e w = 0) ∧
      (∫ w in Ici r, w⁻¹ * e w ∂Q) = a ∧
      (∫ w, |e w / w| ∂Q) = |a| := by
  let A := ∫ w in Ici r, w⁻¹ ∂Q
  have hInv₀ := reciprocal_integrable Q (fun _ => 1) (integrable_const _) hc hQ
  have hInv : Integrable (fun w : ℝ => w⁻¹) Q := by
    simpa only [one_div] using hInv₀
  have hInvR := hInv.restrict (s := Ici r)
  have hMem : ∀ᵐ w ∂Q.restrict (Ici r), r ≤ w :=
    ae_restrict_mem measurableSet_Ici
  have hInvPos := hMem.mono fun w hw => inv_pos.mpr (hc.trans_le (hr.trans hw))
  have hA : 0 < A := by
    change 0 < ∫ w, w⁻¹ ∂Q.restrict (Ici r)
    refine (integral_pos_iff_support_of_nonneg_ae (hInvPos.mono fun _ h => h.le) hInvR).2 ?_
    have hS : (Q.restrict (Ici r)) (Function.support (fun w : ℝ => w⁻¹)) =
        (Q.restrict (Ici r)) univ := measure_congr (hInvPos.mono fun w hw => by
      simpa [Function.mem_support, Set.mem_univ] using hw.ne')
    rw [hS, Measure.restrict_apply_univ]
    exact hMass
  let d := a / A
  let e : ℝ → ℝ := (Ici r).indicator (fun _ => d)
  refine ⟨e, (integrable_const d).indicator measurableSet_Ici, ?_, ?_, ?_⟩
  · intro w hw
    simp [e, not_le.mpr hw]
  · rw [show (∫ w, w⁻¹ * e w ∂Q.restrict (Ici r)) =
        ∫ w, d * w⁻¹ ∂Q.restrict (Ici r) by
      apply integral_congr_ae
      filter_upwards [hMem] with w hw
      simp [e, hw, mul_comm]]
    rw [integral_const_mul]
    change d * A = a
    exact div_mul_cancel₀ _ hA.ne'
  · have heq (w : ℝ) : |e w / w| =
        (Ici r).indicator (fun w => |d| * w⁻¹) w := by
      by_cases hw : r ≤ w
      · simp [e, hw, abs_of_pos (hc.trans_le (hr.trans hw)), div_eq_mul_inv]
      · simp [e, hw]
    simp_rw [heq]
    rw [integral_indicator measurableSet_Ici, integral_const_mul]
    change |d| * A = |a|
    rw [show |d| = |a| / A by rw [abs_div, abs_of_pos hA]]
    exact div_mul_cancel₀ _ hA.ne'

private theorem minimizer_under_upper_tilt (Q : Measure ℝ) (g e : ℝ → ℝ) (hg : Integrable g Q) (he : Integrable e Q)
    {c l r q a : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hq : q ∈ Icc l r)
    (heZero : ∀ w < r, e w = 0)
    (heTilt : (∫ w in Ici r, w⁻¹ * e w ∂Q) = a)
    (hMin : IsMinOn (correction Q (g + e)) (Icc l r) q) :
    let μ := weighted (Q.restrict (Ioo l r)) g
    let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
    (q = r ∨ μ.real (Ioi q) ≤ b - a) ∧ (q = l ∨ b - a ≤ μ.real (Ici q)) := by
  have hSign : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ (g + e) w := by
    filter_upwards [hs] with w hw hwr
    simpa [Pi.add_apply, heZero w hwr.2] using hw hwr
  have hWeighted : weighted (Q.restrict (Ioo l r)) (g + e) =
      weighted (Q.restrict (Ioo l r)) g := by
    unfold weighted
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := Q) measurableSet_Ioo] with w hw
    simp [Pi.add_apply, heZero w hw.2]
  have hgi := reciprocal_integrable Q g hg hc hQ
  have hei := reciprocal_integrable Q e he hc hQ
  have hIntG : Integrable (fun w => w⁻¹ * g w) (Q.restrict (Ici r)) := by
    simpa only [div_eq_mul_inv, mul_comm] using hgi.restrict (s := Ici r)
  have hIntE : Integrable (fun w => w⁻¹ * e w) (Q.restrict (Ici r)) := by
    simpa only [div_eq_mul_inv, mul_comm] using hei.restrict (s := Ici r)
  have hTilt : -(∫ w in Ici r, w⁻¹ * (g + e) w ∂Q) =
      -(∫ w in Ici r, w⁻¹ * g w ∂Q) - a := by
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hIntG hIntE, heTilt]
    ring
  have result := (band_minimizer_iff_tail Q (g + e) (hg.add he) hc hcl hQ hSign hq).mp hMin
  rw [hWeighted, hTilt] at result
  exact result

/-- Available tail gaps that cover the reciprocal error budget preserve the same
minimizing threshold for every signed integrable density perturbation. -/
theorem stable_under_budget (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l r q ρ : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hq : q ∈ Icc l r)
    (hρ : 0 ≤ ρ) :
    let μ := weighted (Q.restrict (Ioo l r)) g
    let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
    ((q = r ∨ μ.real (Ioi q) + ρ ≤ b) ∧ (q = l ∨ b + ρ ≤ μ.real (Ici q))) →
      ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
        IsMinOn (correction Q (g + e)) (Icc l r) q := by
  let P := Q.restrict (Ioo l r)
  let μ := weighted P g
  let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
  have hgi := reciprocal_integrable Q g hg hc hQ
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hgi.restrict.2
  have hCarries : ∀ᵐ w ∂μ, w ∈ Ioo l r :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := Q) measurableSet_Ioo)
  have hMoment := bounded_first_moment μ (hCarries.mono fun _ hw =>
    ⟨hc.trans_le (hcl.trans hw.1.le), hw.2.le⟩)
  change ((q = r ∨ μ.real (Ioi q) + ρ ≤ b) ∧ (q = l ∨ b + ρ ≤ μ.real (Ici q))) →
    ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
      IsMinOn (correction Q (g + e)) (Icc l r) q
  intro h e he hBudget t ht
  change correction Q (g + e) q ≤ correction Q (g + e) t
  have hpos := hQ.mono fun _ hw => hc.trans_le hw
  have hqpos : 0 ≤ q := hc.le.trans (hcl.trans hq.1)
  have htpos : 0 ≤ t := hc.le.trans (hcl.trans ht.1)
  have hsum (u : ℝ) (hu : 0 ≤ u) :
      correction Q (g + e) u = correction Q g u + correction Q e u := by
    unfold correction
    simp only [Pi.add_apply, add_mul]
    exact integral_add (weighted_kernel_integrable Q g hg hpos hu)
      (weighted_kernel_integrable Q e he hpos hu)
  rw [hsum q hqpos, hsum t htpos]
  have hGrowth := tilted_growth μ hMoment hq hρ h.1 h.2 t ht
  have hG : correction Q g q + ρ * |t - q| ≤ correction Q g t := by
    rw [oriented_band_formula Q g hg hc hcl hQ hs hq,
      oriented_band_formula Q g hg hc hcl hQ hs ht]
    change μ.stopLoss q + _ + b*q + ρ * |t - q| ≤ μ.stopLoss t + _ + b*t
    linarith
  have hLip := (error_lipschitz Q e he hc hQ hqpos htpos).trans
    (mul_le_mul_of_nonneg_left hBudget (abs_nonneg (q-t)))
  have hErr := (le_abs_self (correction Q e q - correction Q e t)).trans hLip
  rw [abs_sub_comm q t, mul_comm |t - q| ρ] at hErr
  linarith

/-- With positive mass on the closed upper ray, the two available weighted-tail
gaps characterize the full error budget for retaining the proposed minimizer. -/
theorem stable_iff_tail_budget (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l r q ρ : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hq : q ∈ Icc l r)
    (hρ : 0 ≤ ρ) (hMass : 0 < Q (Ici r)) :
    let μ := weighted (Q.restrict (Ioo l r)) g
    let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
    ((q = r ∨ μ.real (Ioi q) + ρ ≤ b) ∧ (q = l ∨ b + ρ ≤ μ.real (Ici q))) ↔
      ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
        IsMinOn (correction Q (g + e)) (Icc l r) q := by
  refine ⟨stable_under_budget Q g hg hc hcl hQ hs hq hρ, ?_⟩
  intro h
  have hr : c ≤ r := hcl.trans (hq.1.trans hq.2)
  obtain ⟨e, he, heZero, heTilt, heBudget⟩ := realize_upper_tilt Q hc hr hQ hMass ρ
  obtain ⟨f, hf, hfZero, hfTilt, hfBudget⟩ := realize_upper_tilt Q hc hr hQ hMass (-ρ)
  rw [abs_of_nonneg hρ] at heBudget
  rw [abs_neg, abs_of_nonneg hρ] at hfBudget
  have hRight := (minimizer_under_upper_tilt Q g e hg he hc hcl hQ hs hq heZero heTilt
    (h e he heBudget.le)).1
  have hLeft := (minimizer_under_upper_tilt Q g f hg hf hc hcl hQ hs hq hfZero hfTilt
    (h f hf hfBudget.le)).2
  exact ⟨hRight.imp_right (fun h' => by linarith), hLeft.imp_right (fun h' => by linarith)⟩

end CostTransport.ResidualBandStability
