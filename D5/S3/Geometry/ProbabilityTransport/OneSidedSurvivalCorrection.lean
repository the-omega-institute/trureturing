/- GID: D5/S3/Geometry/ProbabilityTransport/OneSidedSurvivalCorrection
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/OneSidedSurvivalCorrection
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: An upper quantile cutoff gives one optimal correction at every survival threshold. -/

import D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
import D5.S3.Analytic.Interpolation.RelativeBandRecovery

namespace CostTransport.OneSidedSurvivalCorrection

open MeasureTheory Set Filter
open scoped NNReal ENNReal

private theorem quantile_tail_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let q := μ.quantile (1 - p)
    μ.real (Ioi q) ≤ p ∧ p ≤ μ.real (Ici q) := by
  classical
  let q := μ.quantile (1 - p)
  have hq : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hleft : 1 - p ≤ μ.real (Iic q) :=
    (Measure.quantile_le_iff (μ := μ) hq).mp le_rfl
  have hcomp := measureReal_add_measureReal_compl (μ := μ) (s := Iic q) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hcomp
  refine ⟨by linarith, ?_⟩
  have hsub : Ioo (1 - p) 1 ⊆ μ.quantile ⁻¹' Ici q ∩ Ioo (0 : ℝ) 1 := by
    intro u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans hu.1, hu.2⟩
    exact ⟨Measure.monotoneOn_quantile hq hu' hu.1.le, hu'⟩
  have hmeasure : volume (Ioo (1 - p) 1) ≤ μ (Ici q) := by
    rw [← Measure.map_quantile_volume_Ioo (μ := μ),
      Measure.map_apply_of_aemeasurable Measure.aemeasurable_quantile_restrict_Ioo
        measurableSet_Ici, Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono hsub
  have hreal := ENNReal.toReal_mono (measure_ne_top μ (Ici q)) hmeasure
  change volume.real (Ioo (1 - p) 1) ≤ μ.real (Ici q) at hreal
  rw [Real.volume_real_Ioo_of_le (show 1 - p ≤ 1 by linarith)] at hreal
  linarith

private noncomputable def cutoffProfile (Δ a q : ℝ) (w : ℝ) : ℝ :=
  (Ioi q).indicator (fun _ => Δ) w + ({q} : Set ℝ).indicator (fun _ => a) w

private theorem cutoffProfile_measurable (Δ a q : ℝ) : Measurable (cutoffProfile Δ a q) :=
  (measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator (measurableSet_singleton q))

private theorem cutoffProfile_bounds {Δ a : ℝ} (ha : a ∈ Icc 0 Δ) (q w : ℝ) :
    0 ≤ cutoffProfile Δ a q w ∧ cutoffProfile Δ a q w ≤ Δ := by
  rcases lt_trichotomy w q with h | rfl | h
  · simp [cutoffProfile, not_lt_of_gt h, h.ne, ha.1.trans ha.2]
  · simpa [cutoffProfile] using ha
  · simp [cutoffProfile, h, h.ne', ha.1.trans ha.2]

private theorem cutoffProfile_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ a q : ℝ) :
    (∫ w, cutoffProfile Δ a q w ∂μ) = μ.real (Ioi q) * Δ + μ.real {q} * a := by
  unfold cutoffProfile
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const _).indicator (measurableSet_singleton q))]
  rw [integral_indicator measurableSet_Ioi, integral_indicator (measurableSet_singleton q)]
  simp [smul_eq_mul, Measure.real_def]

private theorem exists_cutoff_normalized (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Δ : ℝ≥0) {p c : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c)
    (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) :
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ),
      (∫ w, cutoffProfile Δ a q w ∂μ) = (Δ : ℝ) * p := by
  obtain rfl | hp' := eq_or_lt_of_le hp
  · refine ⟨c, ⟨hc.le, le_rfl⟩, 0, ⟨le_rfl, Δ.coe_nonneg⟩, ?_⟩
    have hzero : μ (Ioi c) = 0 := by
      simpa only [Ioi, not_le] using (ae_iff.mp (hμ.mono fun _ hw => hw.2))
    simp [cutoffProfile_mass, Measure.real_def, hzero]
  obtain rfl | hp1' := eq_or_lt_of_le hp1
  · refine ⟨0, ⟨le_rfl, hc.le⟩, 0, ⟨le_rfl, Δ.coe_nonneg⟩, ?_⟩
    have hone : μ (Ioi 0) = 1 := by
      simpa only [measure_univ] using
        ((ae_mem_iff_measure_eq measurableSet_Ioi.nullMeasurableSet).mp
          (hμ.mono fun _ hw => hw.1))
    simp [cutoffProfile_mass, Measure.real_def, hone]
  let q := μ.quantile (1 - p)
  have hpq : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_le : q ≤ c := by
    apply (Measure.quantile_le_iff hpq).mpr
    have h : μ (Iic c) = 1 := by
      simpa only [measure_univ] using
        ((ae_mem_iff_measure_eq measurableSet_Iic.nullMeasurableSet).mp
          (hμ.mono fun _ hw => hw.2))
    simp [h, hp]
  have hq_nonneg : 0 ≤ q := by
    by_contra! hq
    have h : μ (Iic q) = 0 := by
      have hlt : ∀ᵐ w ∂μ, q < w := hμ.mono fun _ hw => hq.trans hw.1
      simpa only [Iic, not_lt] using (ae_iff.mp hlt)
    have hle := (Measure.quantile_le_iff (μ := μ) hpq (x := q)).mp le_rfl
    simp [h] at hle
    linarith
  obtain ⟨hlo, hhi⟩ := quantile_tail_bounds μ hp' hp1'
  change μ.real (Ioi q) ≤ p at hlo
  change p ≤ μ.real (Ici q) at hhi
  have hunion : Ioi q ∪ {q} = Ici q := by
    ext w
    simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Ioi q) ({q} : Set ℝ) :=
    disjoint_left.mpr fun _ hw hq => (ne_of_gt hw) hq
  rw [← hunion, measureReal_union hdisj (measurableSet_singleton q)] at hhi
  let gap := (Δ : ℝ) * p - μ.real (Ioi q) * Δ
  have hgap0 : 0 ≤ gap := by
    dsimp [gap]
    nlinarith [mul_le_mul_of_nonneg_right hlo Δ.coe_nonneg]
  have hgapL : gap ≤ (Δ : ℝ) * μ.real {q} := by
    dsimp [gap]
    nlinarith [mul_le_mul_of_nonneg_right hhi Δ.coe_nonneg]
  let a := gap / μ.real {q}
  have ha : a ∈ Icc 0 (Δ : ℝ) :=
    ⟨div_nonneg hgap0 measureReal_nonneg, div_le_of_le_mul₀ measureReal_nonneg Δ.coe_nonneg hgapL⟩
  refine ⟨q, ⟨hq_nonneg, hq_le⟩, a, ha, ?_⟩
  have hmul : μ.real {q} * a = gap := by
    by_cases h : μ.real {q} = 0
    · have hg0 : gap = 0 := le_antisymm (by simpa only [h, mul_zero] using hgapL) hgap0
      simp [h, hg0]
    · rw [mul_comm]
      exact div_mul_cancel₀ _ h
  rw [cutoffProfile_mass, hmul]
  dsimp [gap]
  ring

private theorem cutoff_maximizes (μ : Measure ℝ) [IsFiniteMeasure μ]
    (Δ : ℝ≥0) {a : ℝ} (ha : a ∈ Icc 0 (Δ : ℝ)) (q : ℝ)
    (k g : ℝ → ℝ) (hg : Integrable g μ) (hmono : Monotone g)
    (hkI : Integrable k μ) (hkB : ∀ᵐ w ∂μ, 0 ≤ k w ∧ k w ≤ Δ)
    (hgk : Integrable (fun w => k w * g w) μ)
    (hmass : (∫ w, k w ∂μ) = ∫ w, cutoffProfile Δ a q w ∂μ) :
    (∫ w, k w * g w ∂μ) ≤ ∫ w, cutoffProfile Δ a q w * g w ∂μ := by
  let f := cutoffProfile Δ a q
  have hfM := cutoffProfile_measurable Δ a q
  have hfB := cutoffProfile_bounds ha q
  have hfI : Integrable f μ := Integrable.of_bound hfM.aestronglyMeasurable Δ
    (ae_of_all _ fun w => (Real.norm_of_nonneg (hfB w).1).trans_le (hfB w).2)
  have hgf : Integrable (fun w => f w * g w) μ :=
    hg.bdd_mul hfM.aestronglyMeasurable
      (ae_of_all _ fun w => (Real.norm_of_nonneg (hfB w).1).trans_le (hfB w).2)
  have hs : ∀ᵐ w ∂μ, 0 ≤ (f w - k w) * (g w - g q) := by
    filter_upwards [hkB] with w hw
    rcases lt_trichotomy w q with h | rfl | h
    · have hf : f w = 0 := by simp [f, cutoffProfile, not_lt_of_gt h, h.ne]
      rw [hf, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hw.1) (sub_nonpos.mpr (hmono h.le))
    · rw [sub_self, mul_zero]
    · have hf : f w = Δ := by simp [f, cutoffProfile, h, h.ne']
      rw [hf]
      exact mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr (hmono h.le))
  have h := integral_nonneg_of_ae hs
  have heq : (fun w => (f w - k w) * (g w - g q)) =
      fun w => (f w * g w - k w * g w) - g q * (f w - k w) := by
    funext w
    ring
  have hdiff : Integrable (fun w => f w * g w - k w * g w) μ := hgf.sub hgk
  have hcenter : Integrable (fun w => g q * (f w - k w)) μ := (hfI.sub hkI).const_mul _
  rw [heq, integral_sub hdiff hcenter,
    integral_sub hgf hgk, integral_const_mul, integral_sub hfI hkI,
    hmass, sub_self, mul_zero, sub_zero] at h
  exact sub_nonneg.mp h

private theorem exists_cutoff_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0)
    {d c : ℝ} (hd : 0 ≤ d) (hcapacity : d ≤ (Δ : ℝ) * μ.real univ)
    (hc : 0 < c) (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) :
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ), (∫ w, cutoffProfile Δ a q w ∂μ) = d := by
  by_cases hcap : (Δ : ℝ) * μ.real univ = 0
  · refine ⟨c, ⟨hc.le, le_rfl⟩, 0, ⟨le_rfl, Δ.coe_nonneg⟩, ?_⟩
    have hzero : μ (Ioi c) = 0 := by
      simpa only [Ioi, not_le] using (ae_iff.mp (hμ.mono fun _ hw => hw.2))
    have hd0 : d = 0 := le_antisymm (hcapacity.trans_eq hcap) hd
    simp [cutoffProfile_mass, Measure.real_def, hzero, hd0]
  have hcap_pos : 0 < (Δ : ℝ) * μ.real univ :=
    lt_of_le_of_ne (mul_nonneg Δ.coe_nonneg measureReal_nonneg) (Ne.symm hcap)
  let m := μ univ
  have hmfin : m ≠ ∞ := measure_ne_top μ univ
  have hmrpos : 0 < m.toReal := pos_of_mul_pos_right hcap_pos Δ.coe_nonneg
  have hm0 : m ≠ 0 := fun h => hmrpos.ne' (by simp [h])
  let μ' := m⁻¹ • μ
  have : IsProbabilityMeasure μ' := ⟨ENNReal.inv_mul_cancel hm0 hmfin⟩
  let p := d / ((Δ : ℝ) * μ.real univ)
  have hp : 0 ≤ p := div_nonneg hd hcap_pos.le
  have hp1 : p ≤ 1 := (div_le_one hcap_pos).mpr hcapacity
  obtain ⟨q, hq, a, ha, hmass⟩ :=
    exists_cutoff_normalized μ' Δ hp hp1 hc (Measure.ae_smul_measure hμ _)
  refine ⟨q, hq, a, ha, ?_⟩
  dsimp [μ'] at hmass
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hmass
  apply mul_left_cancel₀ (inv_ne_zero hmrpos.ne')
  rw [hmass]
  change (Δ : ℝ) * (d / ((Δ : ℝ) * m.toReal)) = m.toReal⁻¹ * d
  field_simp [ne_of_gt (pos_of_mul_pos_left hcap_pos measureReal_nonneg), hmrpos.ne']

open CostTransport.ReciprocalMomentCorrection (correction)

/-- Filling the correcting measure above one cutoff minimizes the absolute error
at every nonnegative threshold when the residual has the same mass and higher support. -/
theorem exists_optimal_cutoff (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Δ : ℝ≥0) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (hν : ∀ᵐ w ∂ν, c ≤ w)
    (hcapacity : ν.real univ ≤ (Δ : ℝ) * μ.real univ) :
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ),
      let f : ℝ → ℝ :=
        (Ioi q).indicator (fun _ => (Δ : ℝ)) + ({q} : Set ℝ).indicator (fun _ => a)
      (∫ w, f w ∂μ) = ν.real univ ∧
      (∀ k : ℝ → ℝ, Measurable k → (∀ᵐ w ∂μ, 0 ≤ k w ∧ k w ≤ Δ) →
        (∫ w, k w ∂μ) = ν.real univ → ∀ t ≥ 0,
        |correction μ f t - correction ν (fun _ => 1) t| ≤
          |correction μ k t - correction ν (fun _ => 1) t|) := by
  obtain ⟨q, hq, a, ha, hf_mass⟩ := exists_cutoff_mass μ Δ measureReal_nonneg hcapacity hc hμ
  let f := cutoffProfile Δ a q
  have hfM := cutoffProfile_measurable Δ a q
  have hfB : ∀ᵐ w ∂μ, 0 ≤ f w ∧ f w ≤ Δ := ae_of_all μ (cutoffProfile_bounds ha q)
  refine ⟨q, hq, a, ha, hf_mass, ?_⟩
  intro k hkM hkB hk_mass t ht
  let g (w : ℝ) := if 0 < w then max (1 - t / w) 0 else 0
  have hmono : Monotone g := by
    intro x y hxy
    by_cases hx : 0 < x
    · have hy : 0 < y := hx.trans_le hxy
      simp only [g, ite_eq_left hx, ite_eq_left hy]
      exact sub_nonneg.mp
        (D5.S3.Analytic.Interpolation.RelativeBandRecovery.survivalKernel_swing
          hx (le_refl x) hxy ht).1
    · simp only [g, ite_eq_right hx]
      split
      · exact le_max_right _ _
      · exact le_rfl
  have hgb (w : ℝ) : 0 ≤ g w ∧ g w ≤ 1 := by
    unfold g
    split
    · rename_i hw
      exact ⟨le_max_right _ _, max_le (by linarith [div_nonneg ht hw.le]) zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgI (m : Measure ℝ) [IsFiniteMeasure m] : Integrable g m :=
    Integrable.of_bound hmono.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (hgb w).1]
        exact (hgb w).2)
  have feature (m : Measure ℝ) (h : ℝ → ℝ) (pos : ∀ᵐ w ∂m, 0 < w) :
      correction m h t = ∫ w, h w * g w ∂m := by
    apply integral_congr_ae
    filter_upwards [pos] with w hw
    simp [g, hw]
  have productI {h : ℝ → ℝ} (hm : Measurable h)
      (hb : ∀ᵐ w ∂μ, 0 ≤ h w ∧ h w ≤ Δ) :
      Integrable (fun w => h w * g w) μ := by
    refine (hgI μ).bdd_mul (c := (Δ : ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    simpa only [Real.norm_of_nonneg hw.1] using hw.2
  have hkI : Integrable k μ :=
    Integrable.of_bound hkM.aestronglyMeasurable Δ (hkB.mono fun w hw => by
      simpa only [Real.norm_of_nonneg hw.1] using hw.2)
  have lower {h : ℝ → ℝ} (hm : Measurable h)
      (hb : ∀ᵐ w ∂μ, 0 ≤ h w ∧ h w ≤ Δ)
      (hInt : Integrable h μ) (hMass : (∫ w, h w ∂μ) = ν.real univ) :
      correction μ h t ≤ correction ν (fun _ => 1) t := by
    rw [feature μ h (hμ.mono fun _ w => w.1), feature ν _ (hν.mono fun _ w => hc.trans_le w)]
    simp only [one_mul]
    calc
      _ ≤ ∫ w, h w * g c ∂μ :=
        integral_mono_ae (productI hm hb) (hInt.mul_const _) (by
          filter_upwards [hμ, hb] with w hw hh
          exact mul_le_mul_of_nonneg_left (hmono hw.2) hh.1)
      _ = ν.real univ * g c := by rw [integral_mul_const, hMass]
      _ = ∫ _w, g c ∂ν := by rw [integral_const, smul_eq_mul]
      _ ≤ ∫ w, g w ∂ν :=
        integral_mono_ae (integrable_const _) (hgI ν) (hν.mono fun _ hw => hmono hw)
  have hfI : Integrable f μ :=
    Integrable.of_bound hfM.aestronglyMeasurable Δ (hfB.mono fun w hw => by
      simpa only [Real.norm_of_nonneg hw.1] using hw.2)
  have hcmp : correction μ k t ≤ correction μ f t := by
    rw [feature μ k (hμ.mono fun _ w => w.1), feature μ f (hμ.mono fun _ w => w.1)]
    exact cutoff_maximizes μ Δ ha q k g (hgI μ) hmono hkI hkB (productI hkM hkB)
      (hk_mass.trans hf_mass.symm)
  change |correction μ f t - correction ν (fun _ => 1) t| ≤
    |correction μ k t - correction ν (fun _ => 1) t|
  rw [abs_of_nonpos (sub_nonpos.mpr (lower hfM hfB hfI hf_mass)),
    abs_of_nonpos (sub_nonpos.mpr (lower hkM hkB hkI hk_mass))]
  linarith

end CostTransport.OneSidedSurvivalCorrection
