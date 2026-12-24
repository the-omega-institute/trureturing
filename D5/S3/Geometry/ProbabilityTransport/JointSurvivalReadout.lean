/- GID: D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointSurvivalReadout
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Joint signed transport for survival and integrated readout tails. -/

import D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped NNReal

namespace CostTransport.JointSurvivalReadout

private noncomputable def flag (r u : ℝ) : ℝ := if r < u then 1 else 0

private theorem abs_flag_sub (r u v : ℝ) :
    |flag r u - flag r v| = (Ico (min u v) (max u v)).indicator (fun _ => (1 : ℝ)) r := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv]
    by_cases hru : r < u
    · simp [flag, hru, hru.trans_le huv, not_le.mpr hru]
    · by_cases hrv : r < v
      · simp [flag, hru, hrv, le_of_not_gt hru]
      · simp [flag, hru, hrv]
  · rw [min_eq_right hvu, max_eq_left hvu]
    by_cases hrv : r < v
    · simp [flag, hrv, hrv.trans_le hvu, not_le.mpr hrv]
    · by_cases hru : r < u
      · simp [flag, hrv, hru, le_of_not_gt hrv]
      · simp [flag, hrv, hru]

private theorem measurable_flag {X : Type*} [MeasurableSpace X]
    {r u : X → ℝ} (hr : Measurable r) (hu : Measurable u) :
    Measurable (fun x => flag (r x) (u x)) :=
  measurable_const.piecewise (measurableSet_lt hr hu) measurable_const

private theorem measurable_crossing {X : Type*} [MeasurableSpace X]
    (h F G : X → ℝ) (hh : Measurable h) (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun z : X × ℝ => |h z.1| * |flag z.2 (F z.1) - flag z.2 (G z.1)|) :=
  (continuous_abs.measurable.comp (hh.comp measurable_fst)).mul
    (continuous_abs.measurable.comp ((measurable_flag measurable_snd
      (hF.comp measurable_fst)).sub (measurable_flag measurable_snd
      (hG.comp measurable_fst))))

private theorem crossing_section (k u v : ℝ) :
    Integrable (fun r => |k| * |flag r u - flag r v|) ∧
      (∫ r, |k| * |flag r u - flag r v|) = |k| * |u - v| := by
  have hm : min u v ≤ max u v := (min_le_left _ _).trans (le_max_left _ _)
  have hlen : max u v - min u v = |u - v| := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hstep (r : ℝ) :
      |k| * |flag r u - flag r v| =
        (Ico (min u v) (max u v)).indicator (fun _ => |k|) r := by
    rw [abs_flag_sub]
    by_cases hr : r ∈ Ico (min u v) (max u v) <;> simp [hr]
  simp_rw [hstep]
  refine ⟨?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  · rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hm,
      hlen, smul_eq_mul, mul_comm]

private theorem cross_fubini {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h F G : X → ℝ) (hh : Measurable h) (hF : Measurable F) (hG : Measurable G)
    (hi : Integrable (fun x => |h x| * |F x - G x|) μ) :
    let K := fun x r => |h x| * |flag r (F x) - flag r (G x)|
    Integrable (fun r => ∫ x, K x r ∂μ) ∧
      (∫ r, ∫ x, K x r ∂μ) = ∫ x, |h x| * |F x - G x| ∂μ := by
  dsimp
  let K := fun x r => |h x| * |flag r (F x) - flag r (G x)|
  have hk : Integrable (Function.uncurry K) (μ.prod volume) := by
    apply (integrable_prod_iff (measurable_crossing h F G hh hF hG).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (crossing_section (h x) (F x) (G x)).1), ?_⟩
    have he (x : X) : (∫ r, ‖K x r‖) = |h x| * |F x - G x| := by
      calc
        _ = ∫ r, K x r := by
          apply integral_congr_ae
          exact ae_of_all _ (fun r =>
            Real.norm_of_nonneg (show 0 ≤ K x r from mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        _ = _ := (crossing_section (h x) (F x) (G x)).2
    change Integrable (fun x => ∫ r, ‖K x r‖) μ
    simpa only [he] using hi
  refine ⟨hk.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hk]
  exact integral_congr_ae (ae_of_all _ (fun x => (crossing_section (h x) (F x) (G x)).2))

/-- Signed mass above a strict threshold in the readout coordinate. -/
noncomputable def tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (h F : X → ℝ) (r : ℝ) : ℝ :=
  ∫ x, h x * flag r (F x) ∂μ

private theorem flag_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → ℝ} (hF : Measurable F) (r : ℝ) :
    Integrable (fun x => flag r (F x)) μ := by
  apply Integrable.of_bound (measurable_flag measurable_const hF).aestronglyMeasurable 1
  exact ae_of_all _ (fun x => by by_cases hr : r < F x <;> simp [flag, hr])

private theorem tail_measurable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {h F : X → ℝ} (hh : Measurable h) (hF : Measurable F) :
    StronglyMeasurable (tail μ h F) := by
  have hs : Measurable (fun z : X × ℝ => h z.1 * flag z.2 (F z.1)) :=
    (hh.comp measurable_fst).mul (measurable_flag measurable_snd (hF.comp measurable_fst))
  exact hs.stronglyMeasurable.integral_prod_left' (μ := μ)

private theorem tail_difference {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h F G : X → ℝ) (hh : Measurable h) (hF : Measurable F) (hG : Measurable G)
    (hi : Integrable (fun x => |h x| * |F x - G x|) μ) (Δ : ℝ≥0)
    (hcap : ∀ᵐ x ∂μ, |h x| ≤ Δ) :
    Integrable (fun r => tail μ h F r - tail μ h G r) ∧
      (∫ r, |tail μ h F r - tail μ h G r|) ≤ ∫ x, |h x| * |F x - G x| ∂μ := by
  obtain ⟨hiM, hM⟩ := cross_fubini μ h F G hh hF hG hi
  have hb (r : ℝ) : |tail μ h F r - tail μ h G r| ≤
      ∫ x, |h x| * |flag r (F x) - flag r (G x)| ∂μ := by
    have mulFlag (U : X → ℝ) (hU : Measurable U) :
        Integrable (fun x => h x * flag r (U x)) μ :=
      (flag_integrable μ hU r).bdd_mul hh.aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hcap)
    rw [tail, tail, ← integral_sub (mulFlag F hF) (mulFlag G hG)]
    simp_rw [← mul_sub]
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ)
        (fun x => h x * (flag r (F x) - flag r (G x))))
  have hD : Integrable (fun r => tail μ h F r - tail μ h G r) :=
    hiM.mono' ((tail_measurable μ hh hF).sub (tail_measurable μ hh hG)).aestronglyMeasurable
      (ae_of_all _ (fun r => by simpa only [Real.norm_eq_abs] using hb r))
  refine ⟨hD, ?_⟩
  rw [← hM]
  exact integral_mono_ae hD.abs hiM (ae_of_all _ hb)

private theorem tail_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : X → ℝ) (hmass : ∫ x, h x ∂μ = 0) (r : ℝ) :
    tail μ h (fun _ => 0) r = 0 := by
  rw [tail, integral_mul_const, hmass, zero_mul]

private theorem tail_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (h F : X → ℝ) (hh : Measurable h) (hF : Measurable F)
    (hFi : Integrable F μ) (Δ : ℝ≥0) (hcap : ∀ᵐ x ∂μ, |h x| ≤ Δ)
    (hmass : ∫ x, h x ∂μ = 0) : Integrable (tail μ h F) := by
  have hprod : Integrable (fun x => |h x| * |F x - 0|) μ := by
    simpa only [sub_zero, Function.comp_apply] using
      hFi.abs.bdd_mul (continuous_abs.measurable.comp hh).aestronglyMeasurable
        (c := (Δ : ℝ)) (by
          change ∀ᵐ x ∂μ, ‖|h x|‖ ≤ Δ
          simpa only [Real.norm_eq_abs, abs_abs] using hcap)
  simpa only [tail_zero μ h hmass, sub_zero] using
    (tail_difference μ h F (fun _ => 0) hh hF measurable_const hprod Δ hcap).1

open CostTransport.GlobalSurvivalQuantization CostTransport.ReciprocalMomentCorrection

/-- The integrated absolute signed tail of the readout. -/
noncomputable def tailNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (h F : X → ℝ) : ℝ := ∫ r, |tail μ h F r|

private theorem paired_readout {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (X × Y)) (hπ : CostTransport.IsCoupling π P Q)
    (h F : X → ℝ) (k G : Y → ℝ) (hh : Measurable h) (hk : Measurable k)
    (hF : Measurable F) (hG : Measurable G) (hFi : Integrable F P) (hGi : Integrable G Q)
    (Δ : ℝ≥0) (hcap : ∀ᵐ w ∂P, |h w| ≤ Δ) (hkcap : ∀ᵐ v ∂Q, |k v| ≤ Δ)
    (hzero : ∫ w, h w ∂P = 0) (kzero : ∫ v, k v ∂Q = 0)
    (transport : ∀ f : Y → ℝ, Integrable f Q →
      (∫ v, k v * f v ∂Q) = ∫ z, h z.1 * f z.2 ∂π) :
    Integrable (tail P h F) ∧ Integrable (tail Q k G) ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ ∫ z, |h z.1| * |F z.1 - G z.2| ∂π ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      |tailNorm P h F - tailNorm Q k G| ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π := by
  have : IsFiniteMeasure (π.map Prod.fst) := hπ.1.symm ▸ inferInstanceAs (IsFiniteMeasure P)
  have : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hfst : MeasurePreserving Prod.fst π P := ⟨measurable_fst, hπ.1⟩
  have hsnd : MeasurePreserving Prod.snd π Q := ⟨measurable_snd, hπ.2⟩
  let H : X × Y → ℝ := h ∘ Prod.fst
  let U : X × Y → ℝ := F ∘ Prod.fst
  let V : X × Y → ℝ := G ∘ Prod.snd
  have hH : Measurable H := hh.comp measurable_fst
  have hU : Measurable U := hF.comp measurable_fst
  have hV : Measurable V := hG.comp measurable_snd
  have hC : ∀ᵐ z ∂π, |H z| ≤ Δ :=
    ae_of_ae_map measurable_fst.aemeasurable
      (p := fun x => |h x| ≤ Δ) (hπ.1.symm ▸ hcap)
  have hDi : Integrable (fun z => |U z - V z|) π :=
    ((hfst.integrable_comp_of_integrable hFi).sub
      (hsnd.integrable_comp_of_integrable hGi)).abs
  have hprod : Integrable (fun z => |H z| * |U z - V z|) π := by
    exact hDi.bdd_mul
      (show AEStronglyMeasurable (fun z => |H z|) π from
        (continuous_abs.measurable.comp hH).aestronglyMeasurable)
      (c := (Δ : ℝ)) (by simpa only [Real.norm_eq_abs, abs_abs] using hC)
  have hT (r : ℝ) : tail P h F r = tail π H U r := by
    rw [tail, tail, ← hπ.1]
    exact integral_map measurable_fst.aemeasurable
      ((hh.mul (measurable_flag measurable_const hF)).aestronglyMeasurable)
  have hS (r : ℝ) : tail Q k G r = tail π H V r :=
    transport _ (flag_integrable Q hG r)
  have il := tail_integrable P h F hh hF hFi Δ hcap hzero
  have ir := tail_integrable Q k G hk hG hGi Δ hkcap kzero
  have idif := tail_difference π H U V hH hU hV hprod Δ hC
  have hweighted : (∫ r, |tail P h F r - tail Q k G r|) ≤
      ∫ z, |H z| * |U z - V z| ∂π := by
    simp_rw [hT, hS]
    exact idif.2
  have hpoint : (∫ r, |tail P h F r - tail Q k G r|) ≤
      (Δ : ℝ) * ∫ z, |U z - V z| ∂π := by
    refine hweighted.trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae hprod (hDi.const_mul Δ)
      (hC.mono (fun z hz => mul_le_mul_of_nonneg_right hz (abs_nonneg (U z - V z))))
  refine ⟨il, ir, hweighted, hpoint, ?_⟩
  calc
    _ = |(∫ r, (|tail P h F r| - |tail Q k G r|))| := by
      rw [integral_sub il.abs ir.abs]
      rfl
    _ ≤ ∫ r, |(|tail P h F r| - |tail Q k G r|)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun r => |tail P h F r| - |tail Q k G r|))
    _ ≤ ∫ r, |tail P h F r - tail Q k G r| := by
      exact integral_mono_ae (il.abs.sub ir.abs).abs (il.sub ir).abs
        (ae_of_all _ (fun _ => abs_abs_sub_abs_le_abs_sub _ _))
    _ ≤ _ := hpoint

private theorem survival_cost {t w v : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (hv : 0 < v) :
    |kernel t w - kernel t v| ≤ |w-v| / max w v := by
  have swing {l r : ℝ} (hl : 0 < l) (hle : l ≤ r) :
      |kernel t r - kernel t l| ≤ (r-l)/r := by
    obtain ⟨hn, hb⟩ :=
      D5.S3.Analytic.Interpolation.RelativeBandRecovery.survivalKernel_swing hl le_rfl hle ht
    exact (abs_of_nonneg hn).trans_le hb
  rcases le_total v w with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact swing hv h
  · rw [abs_sub_comm, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact swing hw h

private theorem survival_measurable (t : ℝ) : Measurable (kernel t) :=
  (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const

private theorem survival_one {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) : kernel t w ≤ 1 :=
  max_le (by linarith [div_nonneg ht hw.le]) zero_le_one

private theorem geometric_cost_int (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    (hpos : ∀ᵐ z ∂π, 0 < z.1 ∧ 0 < z.2) :
    Integrable (fun z => |z.1-z.2| / max z.1 z.2) π := by
  have hm : Measurable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
      (measurable_fst.max measurable_snd)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hpos] with z ⟨hw, hv⟩
  have hp := hw.trans_le (le_max_left z.1 z.2)
  rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hp.le)]
  exact (div_le_one hp).mpr (abs_le.mpr ⟨by linarith [le_max_right z.1 z.2],
    by linarith [le_max_left z.1 z.2]⟩)

private theorem joint_measurable (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (h F G : ℝ → ℝ) (hh : Measurable h) (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F P) (hGi : Integrable G Q) (Δ : ℝ≥0)
    (hcap : ∀ᵐ w ∂P, |h w| ≤ Δ) (hzero : ∫ w, h w ∂P = 0) :
    ∃ k : ℝ → ℝ, Measurable k ∧ (∀ᵐ v ∂Q, |k v| ≤ Δ) ∧ (∫ v, k v ∂Q) = 0 ∧
      (∫ v, max (k v) 0 ∂Q) ≤ (∫ w, max (h w) 0 ∂P) ∧
      (∫ v, max (-k v) 0 ∂Q) ≤ (∫ w, max (-h w) 0 ∂P) ∧
      Integrable (tail P h F) ∧ Integrable (tail Q k G) ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ ∫ z, |h z.1| * |F z.1 - G z.2| ∂π ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      |tailNorm P h F - tailNorm Q k G| ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      ∀ t, 0 ≤ t → |correction P h t - correction Q k t| ≤
        (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
  obtain ⟨k, hk, hkc, hkmean, hp, hn, htransport, htests⟩ :=
    CostTransport.PairedSignedTransport.exists_paired_signed_transport π P Q hπ h
      hh.aemeasurable Δ hcap
  have kzero := hkmean.trans hzero
  obtain ⟨hP, hQ, hweighted, hpoint, hreadout⟩ :=
    paired_readout P Q π hπ h F k G hh hk hF hG hFi hGi Δ hcap hkc hzero kzero htransport
  refine ⟨k, hk, hkc, kzero, hp, hn, hP, hQ, hweighted, hpoint, hreadout, ?_⟩
  intro t ht
  have : IsFiniteMeasure (π.map Prod.fst) := hπ.1.symm ▸ inferInstanceAs (IsFiniteMeasure P)
  have : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hfst := ae_of_ae_map measurable_fst.aemeasurable (p := fun w => 0 < w) (hπ.1.symm ▸ hsP)
  have hsnd := ae_of_ae_map measurable_snd.aemeasurable (p := fun w => 0 < w) (hπ.2.symm ▸ hsQ)
  have hH := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun w => |h w| ≤ Δ) (hπ.1.symm ▸ hcap)
  have formalKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 < w) :
      Integrable (kernel t) μ := by
    apply Integrable.of_bound (survival_measurable t).aestronglyMeasurable 1
    filter_upwards [hμ] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ kernel t w from le_max_right _ _)]
    exact survival_one ht hw
  have hcost := geometric_cost_int π (hfst.and hsnd)
  let m := fun z : ℝ × ℝ => |h z.1| * |kernel t z.1 - kernel t z.2|
  have hm : Integrable m π := by
    have hmeas : Measurable m :=
      (continuous_abs.measurable.comp (hh.comp measurable_fst)).mul
        (continuous_abs.measurable.comp
          (((survival_measurable t).comp measurable_fst).sub
            ((survival_measurable t).comp measurable_snd)))
    apply Integrable.of_bound hmeas.aestronglyMeasurable ((Δ : ℝ) * 2)
    filter_upwards [hfst, hsnd, hH] with z hw hv hz
    have hnon : 0 ≤ m z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg hnon]
    apply mul_le_mul hz _ (abs_nonneg _) Δ.coe_nonneg
    have hn₁ : 0 ≤ kernel t z.1 := le_max_right _ _
    have hn₂ : 0 ≤ kernel t z.2 := le_max_right _ _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hn₁, abs_of_nonneg hn₂]
    simpa only [one_add_one_eq_two] using add_le_add (survival_one ht hw) (survival_one ht hv)
  calc
    _ ≤ ∫ z, m z ∂π := htests (kernel t) (kernel t) (formalKernel P hsP) (formalKernel Q hsQ)
    _ ≤ ∫ z, (Δ : ℝ) * (|z.1-z.2| / max z.1 z.2) ∂π := by
      apply integral_mono_ae hm (hcost.const_mul Δ)
      filter_upwards [hfst, hsnd, hH] with z hw hv hz
      exact mul_le_mul hz (survival_cost ht hw hv) (abs_nonneg _) Δ.coe_nonneg
    _ = _ := integral_const_mul _ _

private theorem finite_target (P Q : Measure ℝ) [IsFiniteMeasure P]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q) : IsFiniteMeasure Q := by
  have : IsFiniteMeasure (π.map Prod.fst) := hπ.1.symm ▸ inferInstanceAs (IsFiniteMeasure P)
  have : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  exact hπ.2 ▸ inferInstanceAs (IsFiniteMeasure (π.map Prod.snd))

private theorem tail_congr_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h k F G : X → ℝ} (hh : h =ᵐ[μ] k) (hF : F =ᵐ[μ] G) :
    tail μ h F = tail μ k G := by
  funext r
  apply integral_congr_ae
  filter_upwards [hh, hF] with x hx hFx
  rw [hx, hFx]

/-- One transported profile controls every survival threshold and the integrated signed tail. -/
theorem joint_transport (P Q : Measure ℝ) [IsFiniteMeasure P]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (h F G : ℝ → ℝ) (hh : AEMeasurable h P)
    (hFi : Integrable F P) (hGi : Integrable G Q) (Δ : ℝ≥0)
    (hcap : ∀ᵐ w ∂P, |h w| ≤ Δ) (hzero : ∫ w, h w ∂P = 0) :
    ∃ k : ℝ → ℝ, Measurable k ∧ (∀ᵐ v ∂Q, |k v| ≤ Δ) ∧ (∫ v, k v ∂Q) = 0 ∧
      (∫ v, max (k v) 0 ∂Q) ≤ (∫ w, max (h w) 0 ∂P) ∧
      (∫ v, max (-k v) 0 ∂Q) ≤ (∫ w, max (-h w) 0 ∂P) ∧
      Integrable (tail P h F) ∧ Integrable (tail Q k G) ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ ∫ z, |h z.1| * |F z.1 - G z.2| ∂π ∧
      (∫ r, |tail P h F r - tail Q k G r|) ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      |tailNorm P h F - tailNorm Q k G| ≤ (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      ∀ t, 0 ≤ t → |correction P h t - correction Q k t| ≤
        (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
  let targetFinite := finite_target P Q π hπ
  let F₀ := hFi.aemeasurable.mk F
  let G₀ := hGi.aemeasurable.mk G
  have hFe : F =ᵐ[P] F₀ := hFi.aemeasurable.ae_eq_mk
  have hGe : G =ᵐ[Q] G₀ := hGi.aemeasurable.ae_eq_mk
  have hf := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun w => F w = F₀ w) (hπ.1.symm ▸ hFe)
  have hg := ae_of_ae_map measurable_snd.aemeasurable
    (p := fun w => G w = G₀ w) (hπ.2.symm ▸ hGe)
  have hcost : (∫ z, |F z.1 - G z.2| ∂π) = ∫ z, |F₀ z.1 - G₀ z.2| ∂π := by
    apply integral_congr_ae
    filter_upwards [hf, hg] with z hzf hzg
    rw [hzf, hzg]
  let h₀ := hh.mk h
  have he : h =ᵐ[P] h₀ := hh.ae_eq_mk
  have hprofile := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun w => h w = h₀ w) (hπ.1.symm ▸ he)
  have hweighted : (∫ z, |h z.1| * |F z.1 - G z.2| ∂π) =
      ∫ z, |h₀ z.1| * |F₀ z.1 - G₀ z.2| ∂π := by
    apply integral_congr_ae
    filter_upwards [hprofile, hf, hg] with z hzh hzf hzg
    rw [hzh, hzf, hzg]
  have hc : ∀ᵐ w ∂P, |h₀ w| ≤ Δ := by
    filter_upwards [he, hcap] with w hew hw
    simpa only [← hew] using hw
  have hz : ∫ w, h₀ w ∂P = 0 := (integral_congr_ae he.symm).trans hzero
  have htail := tail_congr_ae P he hFe
  have htarget (k : ℝ → ℝ) := tail_congr_ae Q (Filter.EventuallyEq.rfl : k =ᵐ[Q] k) hGe
  have hpos : (∫ w, max (h w) 0 ∂P) = ∫ w, max (h₀ w) 0 ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hneg : (∫ w, max (-h w) 0 ∂P) = ∫ w, max (-h₀ w) 0 ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hcorr (t : ℝ) : correction P h t = correction P h₀ t := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hnorm : tailNorm P h F = tailNorm P h₀ F₀ := by
    simp only [tailNorm, htail]
  have htargetNorm (k : ℝ → ℝ) : tailNorm Q k G = tailNorm Q k G₀ := by
    simp only [tailNorm, htarget k]
  simp_rw [hpos, hneg, htail, htarget, hnorm, htargetNorm, hcost, hweighted, hcorr]
  exact joint_measurable P Q π hπ hsP hsQ h₀ F₀ G₀ hh.measurable_mk
    hFi.aemeasurable.measurable_mk hGi.aemeasurable.measurable_mk
    ((integrable_congr hFe).mp hFi) ((integrable_congr hGe).mp hGi) Δ hc hz

private theorem tailNorm_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (h F : X → ℝ) (hh : AEMeasurable h μ)
    (hFi : Integrable F μ) (Δ : ℝ≥0)
    (hc : ∀ᵐ x ∂μ, |h x| ≤ Δ) (hz : ∫ x, h x ∂μ = 0) :
    tailNorm μ h F ≤ (Δ : ℝ) * ∫ x, |F x| ∂μ := by
  let F₀ := hFi.aemeasurable.mk F
  have hFe := hFi.aemeasurable.ae_eq_mk
  have hFi₀ := (integrable_congr hFe).mp hFi
  let g := hh.mk h
  have he : h =ᵐ[μ] g := hh.ae_eq_mk
  have hg : Measurable g := hh.measurable_mk
  have hgc : ∀ᵐ x ∂μ, |g x| ≤ Δ := by
    filter_upwards [he, hc] with x hxe hxc
    simpa only [← hxe] using hxc
  have hgz : ∫ x, g x ∂μ = 0 := (integral_congr_ae he.symm).trans hz
  have ht := tail_congr_ae μ he hFe
  have hprod : Integrable (fun x => |g x| * |F₀ x|) μ :=
    hFi₀.abs.bdd_mul (show AEStronglyMeasurable (fun x => |g x|) μ from
      (continuous_abs.measurable.comp hg).aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs, abs_abs] using hgc)
  have hd := (tail_difference μ g F₀ (fun _ => 0) hg hFi.aemeasurable.measurable_mk
    measurable_const (by simpa only [sub_zero] using hprod) Δ hgc).2
  simp only [tail_zero μ g hgz, sub_zero] at hd
  calc
    _ ≤ ∫ x, |g x| * |F₀ x| ∂μ := by simpa only [tailNorm, ht] using hd
    _ ≤ (Δ : ℝ) * ∫ x, |F₀ x| ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hprod (hFi₀.abs.const_mul Δ)
        (hgc.mono fun x hx => mul_le_mul_of_nonneg_right hx (abs_nonneg (F₀ x)))
    _ = _ := by
      congr 1
      exact integral_congr_ae (hFe.symm.mono fun x hx => congrArg abs hx)

/-- Capped zero-mean profiles satisfying the survival tolerance. -/
def admissible (P : Measure ℝ) (Δ : ℝ≥0) (pos neg ε : ℝ) : Set (ℝ → ℝ) :=
  {h | h ∈ feasible P Δ 0 pos neg ∧ ∀ t, 0 ≤ t → |correction P h t| ≤ ε}

/-- The supremal signed-tail readout at a given survival tolerance. -/
noncomputable def value (P : Measure ℝ) (F : ℝ → ℝ) (Δ : ℝ≥0)
    (pos neg ε : ℝ) : ℝ :=
  sSup ((fun h => tailNorm P h F) '' admissible P Δ pos neg ε)

private theorem admissible_nonempty (P : Measure ℝ) (Δ : ℝ≥0) {pos neg ε : ℝ}
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) (he : 0 ≤ ε) :
    (admissible P Δ pos neg ε).Nonempty := by
  refine ⟨fun _ => 0, ⟨aemeasurable_const, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simpa using hp
  · simpa using hn
  · intro t ht
    simpa [correction] using he

private theorem admissible_values_bounded (P : Measure ℝ) [IsFiniteMeasure P] (F : ℝ → ℝ)
    (hFi : Integrable F P) (Δ : ℝ≥0) (pos neg ε : ℝ) :
    BddAbove ((fun h => tailNorm P h F) '' admissible P Δ pos neg ε) := by
  refine ⟨(Δ : ℝ) * ∫ w, |F w| ∂P, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact tailNorm_bound P h F hh.1.1 hFi Δ hh.1.2.1 hh.1.2.2.1

private theorem value_le_shifted (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G : ℝ → ℝ)
    (hFi : Integrable F P) (hGi : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε : ℝ) (hf : (admissible P Δ pos neg ε).Nonempty) :
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    value P F Δ pos neg ε ≤ value Q G Δ pos neg (ε+C) + D := by
  dsimp
  let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
  let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
  have hbdd := admissible_values_bounded Q G hGi Δ pos neg (ε+C)
  apply csSup_le (hf.image ((fun h => tailNorm P h F)))
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨k, hk, hkc, hkz, hp, hn, _, _, _, _, hc, hs⟩ :=
    joint_transport P Q π hπ hsP hsQ h F G hh.1.1 hFi hGi Δ hh.1.2.1 hh.1.2.2.1
  have hkf : k ∈ admissible Q Δ pos neg (ε+C) := by
    refine ⟨⟨hk.aemeasurable, hkc, hkz, hp.trans hh.1.2.2.2.1, hn.trans hh.1.2.2.2.2⟩, ?_⟩
    intro t ht
    calc
      _ = |correction P h t - (correction P h t - correction Q k t)| := by
        rw [sub_sub_cancel]
      _ ≤ |correction P h t| + |correction P h t - correction Q k t| := abs_sub _ _
      _ ≤ _ := add_le_add (hh.2 t ht) (hs t ht)
  have hv := le_csSup hbdd (mem_image_of_mem ((fun h => tailNorm Q h G)) hkf)
  have hd := (abs_le.mp hc).2
  change tailNorm P h F - tailNorm Q k G ≤ D at hd
  change tailNorm Q k G ≤ value Q G Δ pos neg (ε+C) at hv
  change tailNorm P h F ≤ value Q G Δ pos neg (ε+C) + D
  linarith

/-- The two readout suprema compare at tolerances enlarged by the shared survival bound. -/
theorem shifted_both (P Q : Measure ℝ) [IsFiniteMeasure P]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G : ℝ → ℝ)
    (hFi : Integrable F P) (hGi : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε : ℝ)
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) (he : 0 ≤ ε) :
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    value P F Δ pos neg ε ≤ value Q G Δ pos neg (ε+C) + D ∧
    value Q G Δ pos neg ε ≤ value P F Δ pos neg (ε+C) + D := by
  dsimp
  let targetFinite := finite_target P Q π hπ
  have hfP := admissible_nonempty P Δ hp hn he
  have hfQ := admissible_nonempty Q Δ hp hn he
  refine ⟨value_le_shifted P Q π hπ hsP hsQ F G hFi hGi Δ pos neg ε hfP, ?_⟩
  have hswap : CostTransport.IsCoupling (π.map Prod.swap) Q P :=
    ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2,
     by rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1⟩
  have hgeom : (∫ z, |z.1-z.2| / max z.1 z.2 ∂(π.map Prod.swap)) =
      ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
    have hm : Measurable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) :=
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
        (measurable_fst.max measurable_snd)
    rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp [abs_sub_comm, max_comm])
  have hobj : (∫ z, |G z.1 - F z.2| ∂(π.map Prod.swap)) = ∫ z, |F z.1 - G z.2| ∂π := by
    have hf : MeasurePreserving Prod.snd (π.map Prod.swap) P := ⟨measurable_snd, hswap.2⟩
    have hg : MeasurePreserving Prod.fst (π.map Prod.swap) Q := ⟨measurable_fst, hswap.1⟩
    have hm : Integrable (fun z : ℝ × ℝ => |G z.1 - F z.2|) (π.map Prod.swap) :=
      ((hg.integrable_comp_of_integrable hGi).sub (hf.integrable_comp_of_integrable hFi)).abs
    rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => abs_sub_comm _ _)
  simpa only [hgeom, hobj] using
    value_le_shifted Q P (π.map Prod.swap) hswap hsQ hsP G F hGi hFi Δ pos neg ε hfQ

private theorem admissible_scale (P : Measure ℝ) {Δ : ℝ≥0} {pos neg ε C : ℝ}
    {h : ℝ → ℝ} (hh : h ∈ admissible P Δ pos neg (ε + C))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrε : r * (ε + C) = ε) :
    (fun w => r * h w) ∈ admissible P Δ pos neg ε := by
  rcases hh with ⟨⟨hm, hc, hz, hp, hn⟩, hs⟩
  have hscale (x : ℝ) (hx : 0 ≤ x) : r * x ≤ x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ hx
  have hpart (f : ℝ → ℝ) :
      (∫ w, max (r * f w) 0 ∂P) ≤ ∫ w, max (f w) 0 ∂P := by
    have hmax (w : ℝ) : max (r * f w) 0 = r * max (f w) 0 := by
      simpa only [mul_zero] using (mul_max_of_nonneg (f w) 0 hr).symm
    simp_rw [hmax, integral_const_mul]
    exact hscale _ (integral_nonneg fun _ => le_max_right _ _)
  refine ⟨⟨aemeasurable_const.mul hm, ?_, ?_, (hpart h).trans hp, ?_⟩, ?_⟩
  · filter_upwards [hc] with w hw
    rw [abs_mul, abs_of_nonneg hr]
    exact (hscale _ (abs_nonneg _)).trans hw
  · rw [integral_const_mul, hz, mul_zero]
  · simp_rw [← mul_neg]
    exact (hpart (fun w => -h w)).trans hn
  · intro t ht
    simp only [correction, mul_assoc, integral_const_mul, abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hs t ht) hr).trans_eq hrε

private theorem tailNorm_scale (P : Measure ℝ) (h F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    tailNorm P (fun w => r * h w) F = r * tailNorm P h F := by
  simp only [tailNorm, tail, mul_assoc, integral_const_mul, abs_mul, abs_of_nonneg hr]

private theorem value_upper (P : Measure ℝ) [IsFiniteMeasure P] (F : ℝ → ℝ)
    (hFi : Integrable F P) (Δ : ℝ≥0) (pos neg ε : ℝ)
    (hf : (admissible P Δ pos neg ε).Nonempty) :
    value P F Δ pos neg ε ≤ (Δ : ℝ) * ∫ w, |F w| ∂P := by
  apply csSup_le (hf.image _)
  rintro _ ⟨h, hh, rfl⟩
  exact tailNorm_bound P h F hh.1.1 hFi Δ hh.1.2.1 hh.1.2.2.1

private theorem scaled_value_le (P : Measure ℝ) [IsFiniteMeasure P] (F : ℝ → ℝ)
    (hFi : Integrable F P) (Δ : ℝ≥0) (pos neg : ℝ)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hf : (admissible P Δ pos neg ε).Nonempty) :
    ε / (ε + C) * value P F Δ pos neg (ε + C) ≤ value P F Δ pos neg ε := by
  let r := ε / (ε + C)
  have hd : 0 < ε + C := by linarith
  have hr : 0 < r := div_pos hε hd
  have hr₁ : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hrε : r * (ε + C) = ε := div_mul_cancel₀ ε hd.ne'
  have hbdd := admissible_values_bounded P F hFi Δ pos neg ε
  have hnonempty : (admissible P Δ pos neg (ε + C)).Nonempty := by
    obtain ⟨h, hh⟩ := hf
    exact ⟨h, hh.1, fun t ht => (hh.2 t ht).trans (le_add_of_nonneg_right hC)⟩
  change r * value P F Δ pos neg (ε + C) ≤ _
  rw [mul_comm r, ← le_div_iff₀ hr]
  apply csSup_le (hnonempty.image (fun h => tailNorm P h F))
  rintro _ ⟨h, hh, rfl⟩
  have hscaled := admissible_scale P hh hr.le hr₁ hrε
  have hs := le_csSup hbdd (mem_image_of_mem (fun h => tailNorm P h F) hscaled)
  change tailNorm P (fun w => r * h w) F ≤ value P F Δ pos neg ε at hs
  rw [tailNorm_scale P h F hr.le] at hs
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hs)

/-- Positive survival tolerance permits comparison at the original tolerance on both measures. -/
theorem same_tolerance (P Q : Measure ℝ) [IsFiniteMeasure P]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G : ℝ → ℝ)
    (hFi : Integrable F P) (hGi : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε : ℝ) (hε : 0 < ε)
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) :
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    let M := (Δ : ℝ) * max (∫ w, |F w| ∂P) (∫ v, |G v| ∂Q)
    |value P F Δ pos neg ε - value Q G Δ pos neg ε| ≤
      ε / (ε + C) * D + C / (ε + C) * M := by
  dsimp
  let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
  let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
  let M := (Δ : ℝ) * max (∫ w, |F w| ∂P) (∫ v, |G v| ∂Q)
  have hP := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun w => 0 < w) (hπ.1.symm ▸ hsP)
  have hC : 0 ≤ C := mul_nonneg Δ.coe_nonneg (integral_nonneg_of_ae
    (hP.mono fun z hz => div_nonneg (abs_nonneg _) (hz.le.trans (le_max_left _ _))))
  let r := ε / (ε + C)
  have hd : 0 < ε + C := by linarith
  have hr : 0 ≤ r := (div_pos hε hd).le
  have hr₁ : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have hratio : 1 - r = C / (ε + C) := by
    dsimp [r]
    field_simp
    ring
  let targetFinite := finite_target P Q π hπ
  have hfP := admissible_nonempty P Δ hp hn hε.le
  have hfQ := admissible_nonempty Q Δ hp hn hε.le
  obtain ⟨hPQ, hQP⟩ := shifted_both P Q π hπ hsP hsQ F G hFi hGi Δ pos neg ε hp hn hε.le
  change value P F Δ pos neg ε ≤ value Q G Δ pos neg (ε + C) + D at hPQ
  change value Q G Δ pos neg ε ≤ value P F Δ pos neg (ε + C) + D at hQP
  have hPscaled := scaled_value_le P F hFi Δ pos neg hε hC hfP
  have hQscaled := scaled_value_le Q G hGi Δ pos neg hε hC hfQ
  have hPupper := (value_upper P F hFi Δ pos neg ε hfP).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) Δ.coe_nonneg : _ ≤ M)
  have hQupper := (value_upper Q G hGi Δ pos neg ε hfQ).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) Δ.coe_nonneg : _ ≤ M)
  have hbound {A B B' : ℝ} (hAB : A ≤ B' + D) (hB : r * B' ≤ B) (hA : A ≤ M) :
      A - B ≤ r * D + (1 - r) * M := calc
    A - B = (r * A - B) + (1 - r) * A := by ring
    _ ≤ r * D + (1 - r) * M := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hA hr₁)
      have h := mul_le_mul_of_nonneg_left hAB hr
      rw [mul_add] at h
      linarith
  change |value P F Δ pos neg ε - value Q G Δ pos neg ε| ≤ r * D + C / (ε + C) * M
  rw [← hratio]
  exact abs_sub_le_iff.mpr ⟨hbound hPQ hQscaled hPupper, hbound hQP hPscaled hQupper⟩

end CostTransport.JointSurvivalReadout
