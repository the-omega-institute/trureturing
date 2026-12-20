/- GID: D5/S3/Geometry/ProbabilityTransport/StopLossBandCrossing
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/StopLossBandCrossing
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: An oriented survival band has an exact endpoint-aware weighted-tail minimizer test. -/

import D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Weighted-tail minimizers on a residual band

Secant bounds and continuity of finite tail measures characterize minimizers
of a stop-loss objective on a closed interval. The residual restricted to a band
with nonnegative density has this form with a signed affine slope.
-/

namespace CostTransport.StopLossBandCrossing

open Set MeasureTheory
open scoped ENNReal

private theorem secant (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {x y : ℝ} (hxy : x ≤ y) :
    (y-x) * μ.real (Ici y) ≤ μ.stopLoss x - μ.stopLoss y ∧
      μ.stopLoss x - μ.stopLoss y ≤ (y-x) * μ.real (Ioi x) := by
  let low := (Ici y).indicator (fun _ : ℝ => y-x)
  let high := (Ioi x).indicator (fun _ : ℝ => y-x)
  have hlo : Integrable low μ := (integrable_const _).indicator measurableSet_Ici
  have hhi : Integrable high μ := (integrable_const _).indicator measurableSet_Ioi
  have hin : Integrable (fun w => max (w-x) 0 - max (w-y) 0) μ :=
    (μ.stopLoss_integrable hm x).sub (μ.stopLoss_integrable hm y)
  have low_le (w : ℝ) : low w ≤ max (w-x) 0 - max (w-y) 0 := by
    by_cases hw : y ≤ w
    · simp [low, hw, max_eq_left (sub_nonneg.mpr (hxy.trans hw))]
    · simpa [low, hw] using
        (sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_left hxy w)))
  have le_high (w : ℝ) : max (w-x) 0 - max (w-y) 0 ≤ high w := by
    by_cases hw : x < w
    · rw [show high w = y-x by simp [high, hw], max_eq_left (sub_nonneg.mpr hw.le)]
      have hs : w-y ≤ max (w-y) 0 := le_max_left _ _
      linarith
    · simp [high, hw, max_eq_right (sub_nonpos.mpr (le_of_not_gt hw)),
        max_eq_right (sub_nonpos.mpr ((le_of_not_gt hw).trans hxy))]
  have hleft := integral_mono hlo hin low_le
  have hright := integral_mono hin hhi le_high
  change (∫ w, low w ∂μ) ≤ ∫ w, max (w-x) 0 - max (w-y) 0 ∂μ at hleft
  change (∫ w, max (w-x) 0 - max (w-y) 0 ∂μ) ≤ ∫ w, high w ∂μ at hright
  rw [integral_sub (μ.stopLoss_integrable hm x) (μ.stopLoss_integrable hm y)] at hleft hright
  rw [show (∫ w, low w ∂μ) = (y-x)*μ.real (Ici y) by
    simp [low, integral_indicator_const, measurableSet_Ici, mul_comm]] at hleft
  rw [show (∫ w, high w ∂μ) = (y-x)*μ.real (Ioi x) by
    simp [high, integral_indicator_const, measurableSet_Ioi, mul_comm]] at hright
  exact ⟨hleft, hright⟩

private theorem band_sufficient (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {l r b q : ℝ} (_hq : q ∈ Icc l r)
    (hconditions : (q = r ∨ μ.real (Ioi q) ≤ b) ∧ (q = l ∨ b ≤ μ.real (Ici q))) :
    IsMinOn (fun t => μ.stopLoss t + b*t) (Icc l r) q := by
  intro t ht
  change μ.stopLoss q + b*q ≤ μ.stopLoss t + b*t
  by_cases h : q ≤ t
  · rcases hconditions.1 with hr | hR
    · have : t = q := le_antisymm (hr.symm ▸ ht.2) h
      simp [this]
    · have hsec := (secant μ hm h).2
      have hmul := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr h)
      linarith
  · have htq := le_of_not_ge h
    rcases hconditions.2 with hl | hL
    · have : t = q := le_antisymm htq (hl.symm ▸ ht.1)
      simp [this]
    · have hsec := (secant μ hm htq).1
      have hmul := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr htq)
      linarith

private theorem right_necessary (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {l r b q : ℝ} (hq : q ∈ Icc l r)
    (hmin : IsMinOn (fun t => μ.stopLoss t + b*t) (Icc l r) q) (hqr : q < r) :
    μ.real (Ioi q) ≤ b := by
  let T := {a : ℚ // q < (a : ℝ) ∧ (a : ℝ) < r}
  let t (a : T) : ℝ := (a.1 : ℝ)
  have hte (a : T) : t a ∈ Icc l r := ⟨hq.1.trans a.2.1.le, a.2.2.le⟩
  have hnear (a : T) : μ.real (Ioi (t a)) ≤ b := by
    have hx : q < t a := a.2.1
    have hsec := (secant μ hm hx.le).1
    have hs : μ.stopLoss q + b*q ≤ μ.stopLoss (t a) + b*t a := hmin (hte a)
    have hmul := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hx)).1
      (show (t a-q)*μ.real (Ici (t a)) ≤ (t a-q)*b by linarith)
    exact (measureReal_mono Ioi_subset_Ici_self).trans hmul
  obtain ⟨z, hqz, hzr⟩ := exists_rat_btwn hqr
  have hb : 0 ≤ b := ENNReal.toReal_nonneg.trans (hnear ⟨z, hqz, hzr⟩)
  have hU : (⋃ a : T, Ioi (t a)) = Ioi q := by
    ext u
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨a, ha⟩
      exact a.2.1.trans ha
    · intro hu
      obtain ⟨a, hqa, ha⟩ := exists_rat_btwn (lt_min hqr hu)
      exact ⟨⟨a, hqa, ha.trans_le (min_le_left _ _)⟩, ha.trans_le (min_le_right _ _)⟩
  have hA : Antitone (fun a : T => Ioi (t a)) := by
    intro a z haz
    apply Ioi_subset_Ioi
    change (a.1 : ℝ) ≤ (z.1 : ℝ)
    exact_mod_cast (show a.1 ≤ z.1 from haz)
  have hmass : μ (Ioi q) ≤ ENNReal.ofReal b := by
    rw [← hU, hA.measure_iUnion]
    exact iSup_le fun a => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hb).mpr (hnear a)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hb).mp hmass

private theorem left_necessary (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {l r b q : ℝ} (hq : q ∈ Icc l r)
    (hmin : IsMinOn (fun t => μ.stopLoss t + b*t) (Icc l r) q) (hlq : l < q) :
    b ≤ μ.real (Ici q) := by
  let T := {a : ℚ // l < (a : ℝ) ∧ (a : ℝ) < q}
  let t (a : T) : ℝ := (a.1 : ℝ)
  have hte (a : T) : t a ∈ Icc l r := ⟨a.2.1.le, a.2.2.le.trans hq.2⟩
  have hnear (a : T) : b ≤ μ.real (Ioi (t a)) := by
    have hx : t a < q := a.2.2
    have hsec := (secant μ hm hx.le).2
    have hs : μ.stopLoss q + b*q ≤ μ.stopLoss (t a) + b*t a := hmin (hte a)
    exact (mul_le_mul_iff_of_pos_left (sub_pos.mpr hx)).1
      (show (q-t a)*b ≤ (q-t a)*μ.real (Ioi (t a)) by linarith)
  have hI : (⋂ a : T, Ioi (t a)) = Ici q := by
    ext u
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro hu
      by_contra! h
      obtain ⟨a, ha, haq⟩ := exists_rat_btwn (max_lt hlq h)
      exact (not_lt_of_ge ((le_max_right _ _).trans ha.le)) (hu ⟨a, (le_max_left _ _).trans_lt ha, haq⟩)
    · intro hu a
      exact a.2.2.trans_le hu
  have hA : Antitone (fun a : T => Ioi (t a)) := by
    intro a z haz
    apply Ioi_subset_Ioi
    change (a.1 : ℝ) ≤ (z.1 : ℝ)
    exact_mod_cast (show a.1 ≤ z.1 from haz)
  obtain ⟨z, hlz, hzq⟩ := exists_rat_btwn hlq
  have hmass : ENNReal.ofReal b ≤ μ (Ici q) := by
    rw [← hI, hA.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet)
      ⟨⟨z, hlz, hzq⟩, measure_ne_top μ _⟩]
    exact le_iInf fun a => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (hnear a)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hmass

private theorem band_minimizer_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : Integrable (fun w : ℝ => w) μ) {l r b q : ℝ} (hq : q ∈ Icc l r) :
    IsMinOn (fun t => μ.stopLoss t + b*t) (Icc l r) q ↔
      (q = r ∨ μ.real (Ioi q) ≤ b) ∧ (q = l ∨ b ≤ μ.real (Ici q)) := by
  refine ⟨fun hmin => ⟨?_, ?_⟩, band_sufficient μ hm hq⟩
  · rcases hq.2.eq_or_lt with he | hlt
    · exact Or.inl he
    · exact Or.inr (right_necessary μ hm hq hmin hlt)
  · rcases hq.1.eq_or_lt with he | hlt
    · exact Or.inl he.symm
    · exact Or.inr (left_necessary μ hm hq hmin hlt)

open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.InfiniteReciprocalSurvival (weighted weighted_correction_eq)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)
open CostTransport.SeparatedSurvivalResidual (residual_affine)

private theorem oriented_band_formula (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l r t : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (ht : t ∈ Icc l r) :
    correction Q g t = (weighted (Q.restrict (Ioo l r)) g).stopLoss t
      + (∫ w in Ici r, g w ∂Q)
      + (-(∫ w in Ici r, w⁻¹ * g w ∂Q)) * t := by
  let P := Q.restrict (Ioo l r)
  let H := Q.restrict (Ici r)
  let M := Q.restrict (Iio r)
  have hInt := weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw)
    ((hc.le.trans hcl).trans ht.1)
  have hsplit : correction Q g t = correction H g t + correction M g t := by
    unfold correction
    simpa only [compl_Ici, H, M] using
      (integral_add_compl (measurableSet_Ici (a := r)) hInt).symm
  have hRest : correction M g t = correction P g t := by
    unfold correction
    have hs := integral_add_compl (measurableSet_Ioi (a := l))
      (hInt.restrict : Integrable _ M)
    rw [compl_Ioi] at hs
    have hz : ∫ w in Iic l, g w * max (1-t/w) 0 ∂M = 0 := by
      apply integral_eq_zero_of_ae
      have hpos : ∀ᵐ w ∂(M.restrict (Iic l)), c ≤ w :=
        ae_restrict_of_ae (ae_restrict_of_ae hQ)
      filter_upwards [hpos, ae_restrict_mem (μ := M) (s := Iic l) measurableSet_Iic] with w hw hw'
      have htw : w ≤ t := hw'.trans ht.1
      have hk : max (1-t/w) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ (hc.trans_le hw)).mpr (by simpa using htw)))
      simp [hk]
    rw [hz, add_zero] at hs
    have hP : M.restrict (Ioi l) = P := by
      rw [show M = Q.restrict (Iio r) from rfl, Measure.restrict_restrict measurableSet_Ioi]
      rfl
    exact hP ▸ hs.symm
  have hP : ∀ᵐ w ∂P, 0 < w ∧ 0 ≤ g w := by
    filter_upwards [ae_restrict_of_ae hQ (s := Ioo l r),
      ae_restrict_of_ae hs (s := Ioo l r),
      ae_restrict_mem (μ := Q) (s := Ioo l r) measurableSet_Ioo] with w hw ha hw'
    exact ⟨hc.trans_le hw, ha hw'⟩
  have hLow : (weighted P g).stopLoss t = correction P g t := by
    let hm : AEMeasurable g P := hg.restrict.aemeasurable
    let g' := hm.mk g
    have heq : g =ᵐ[P] g' := hm.ae_eq_mk
    have hρ : weighted P g = weighted P g' := by
      unfold weighted
      apply withDensity_congr_ae
      filter_upwards [heq] with w hw
      rw [hw]
    rw [hρ, weighted_correction_eq P g' hm.measurable_mk]
    · apply integral_congr_ae
      filter_upwards [heq] with w hw
      rw [hw]
    · filter_upwards [hP, heq] with w hw he
      exact ⟨hw.1, he ▸ hw.2⟩
  have hH : ∀ᵐ w ∂H, r ≤ w :=
    ae_restrict_mem (μ := Q) (s := Ici r) measurableSet_Ici
  rw [hsplit, hRest, ← hLow,
    residual_affine H g hg.restrict (hc.trans_le (hcl.trans (ht.1.trans ht.2))) ht.2 hH]
  dsimp only [P, H]
  ring

/-- On a nonnegative open band, a threshold minimizes the residual exactly when its
open and closed reciprocal-weighted tails bracket the signed slope on the available sides. -/
theorem band_minimizer_iff_tail (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l r q : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hq : q ∈ Icc l r) :
    let μ := weighted (Q.restrict (Ioo l r)) g
    let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
    IsMinOn (correction Q g) (Icc l r) q ↔
      (q = r ∨ μ.real (Ioi q) ≤ b) ∧ (q = l ∨ b ≤ μ.real (Ici q)) := by
  let P := Q.restrict (Ioo l r)
  let μ := weighted P g
  let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
  have hgi : Integrable (fun w => g w / w) Q := by
    simp only [div_eq_mul_inv]
    refine hg.mul_bdd (c := c⁻¹) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [hQ] with w hw
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hw))]
    exact (inv_le_inv₀ (hc.trans_le hw) hc).mpr hw
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hgi.restrict.2
  have hCarries : ∀ᵐ w ∂μ, w ∈ Ioo l r :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := Q) measurableSet_Ioo)
  have hMoment : Integrable (fun w : ℝ => w) μ := by
    refine Integrable.of_bound aestronglyMeasurable_id r ?_
    filter_upwards [hCarries] with w hw
    rw [Real.norm_of_nonneg ((hc.le.trans hcl).trans hw.1.le)]
    exact hw.2.le
  change IsMinOn (correction Q g) (Icc l r) q ↔
    (q = r ∨ μ.real (Ioi q) ≤ b) ∧ (q = l ∨ b ≤ μ.real (Ici q))
  refine Iff.trans ?_ (band_minimizer_iff μ hMoment hq)
  constructor <;> intro h t ht
  · have hh : correction Q g q ≤ correction Q g t := h ht
    rw [oriented_band_formula Q g hg hc hcl hQ hs hq,
      oriented_band_formula Q g hg hc hcl hQ hs ht] at hh
    change μ.stopLoss q + _ + b*q ≤ μ.stopLoss t + _ + b*t at hh
    change μ.stopLoss q + b*q ≤ μ.stopLoss t + b*t
    linarith
  · have hh : μ.stopLoss q + b*q ≤ μ.stopLoss t + b*t := h ht
    change correction Q g q ≤ correction Q g t
    rw [oriented_band_formula Q g hg hc hcl hQ hs hq,
      oriented_band_formula Q g hg hc hcl hQ hs ht]
    change μ.stopLoss q + _ + b*q ≤ μ.stopLoss t + _ + b*t
    linarith

end CostTransport.StopLossBandCrossing
