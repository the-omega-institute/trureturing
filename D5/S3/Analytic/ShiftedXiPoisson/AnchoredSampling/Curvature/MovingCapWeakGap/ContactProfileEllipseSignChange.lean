/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Cubic correction to the signed ellipse cap formula. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped Interval Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange

noncomputable section

private theorem omitted_ellipse_signed_integral {H D L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL0 : 0 ≤ L) (hU : L ≤ √(1/H+1/D)) :
    let a := H*D/(H+D)
    (∫ z : ℝ × ℝ, if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1 then -z.2 else 0) =
      (2/(3*D*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) := by
  intro a
  let B := H+D
  let C := √(1/H+1/D)
  let m := H/B
  have hB : 0 < B := add_pos hH hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hC : a*C^2 = 1 := by
    dsimp only [C,a]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hH.ne',hD.ne',hB.ne']
    ring
  let f (z : ℝ × ℝ) := if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1 then -z.2 else 0
  have hfMeas : Measurable f := by
    have hCut : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
    have hEnergy : Measurable (fun z : ℝ × ℝ => H*z.1^2+D*z.2^2) := by fun_prop
    exact Measurable.ite
      ((measurableSet_lt measurable_const hCut).inter
        (measurableSet_lt hEnergy measurable_const)) (by fun_prop) measurable_const
  have hf : Integrable f volume := by
    refine (weighted_ellipse_integral hH hD).1.mono' hfMeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : H*z.1^2+D*z.2^2<1
    · by_cases hp : L < z.1-z.2
      · simp only [f,hp,hz,and_self,ite_true,Real.norm_eq_abs,abs_neg,le_refl]
      · simp only [f,hp,hz,false_and,ite_false,ite_true,norm_zero,abs_nonneg]
    · simp only [f,hz,and_false,ite_false,norm_zero,le_refl]
  let T := ellipseCapChart m
  let g (z : ℝ × ℝ) := if L < z.1 ∧ a*z.1^2+B*z.2^2<1 then m*z.1-z.2 else 0
  have hT : MeasurePreserving T volume volume := ellipse_cap_chart_measurePreserving m
  have hfg (z : ℝ × ℝ) : f (T z) = g z := by
    have hEnergy : H*(T z).1^2+D*(T z).2^2 = a*z.1^2+B*z.2^2 :=
      ellipse_cap_chart_energy hB.ne' z
    have hDiff : (T z).1-(T z).2 = z.1 := by simp [T,ellipseCapChart]
    unfold f g
    rw [hEnergy,hDiff]
    simp only [T,ellipseCapChart,neg_sub]
  have hComp : Integrable (f ∘ T) volume := by
    apply Integrable.comp_measurable _ hT.measurable
    rwa [hT.map_eq]
  have hInt : Integrable g volume := hComp.congr (Filter.Eventually.of_forall hfg)
  change (∫ z, f z) = _
  rw [← hT.map_eq,integral_map_of_stronglyMeasurable hT.measurable hfMeas.stronglyMeasurable]
  calc
    (∫ z, f (T z)) = ∫ z, g z := integral_congr_ae (Filter.Eventually.of_forall hfg)
    _ = ∫ p : ℝ, ∫ x : ℝ, g (p,x) := integral_prod g hInt
    _ = ∫ p in Ioo L C, 2*m*p*√((1-a*p^2)/B) := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun p => ?_
      change (∫ x : ℝ, if L < p ∧ a*p^2+B*x^2<1 then m*p-x else 0) = _
      rw [ellipse_cap_slice ha hB hL0 hC hC0]
      by_cases hp : p ∈ Ioo L C
      · rw [ite_eq_left hp,indicator_of_mem hp]
      · rw [ite_eq_right hp,indicator_of_notMem hp]
    _ = (2*m/√B)*(∫ p in Ioo L C, p*√(1-a*p^2)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro p hp
      dsimp only
      rw [Real.sqrt_div' _ hB.le]
      ring
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hU,
        integral_ellipse_cap_profile ha hU hL0 hC]
      have haD : a*D⁻¹ = m := by
        dsimp only [a,m,B]
        field_simp [hD.ne',hB.ne']
      have hS : 0 < √B := Real.sqrt_pos.2 hB
      field_simp [hS.ne', hD.ne',ha.ne']
      field_simp [hD.ne'] at haD
      linear_combination 2*(1-a*L^2)^((3:ℝ)/2)*haD



private theorem positive_cap_slice {H D δ v : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hδb : δ ≤ 1/√H) (hδD : D * δ^2 ≤ 1) :
    let b := 1/√H
    let L := b - δ
    (∫ u : ℝ, if L < u-v ∧ H*u^2+D*v^2 < 1 then max 0 v else 0) =
    if v ∈ Ioo 0 δ then v * max 0 (b * √(1-D*v^2) - (L+v)) else 0 := by
  intro b L
  have hL : 0 ≤ L := sub_nonneg.mpr hδb
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsq : H * b^2 = 1 := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt hH.le, one_pow]
    field_simp [hH.ne']
  by_cases hv : v ∈ Ioo (0:ℝ) δ
  · rw [ite_eq_left hv]
    have hV0 : 0 < v := hv.1
    have hp : 0 ≤ 1-D*v^2 := by
      have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0.le hv.2.le 2) hD.le
      linarith only [hx, hδD]
    let R := b * √(1-D*v^2)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hRsq : H * R^2 = 1-D*v^2 := by
      dsimp only [R]
      rw [mul_pow, ← mul_assoc, hbsq, one_mul, Real.sq_sqrt hp]
    have hPred (u : ℝ) :
        (L<u-v ∧ H*u^2+D*v^2<1) ↔ u ∈ Ioo (L+v) R := by
      constructor
      · intro hu
        have hLo : L+v<u := by linarith only [hu.1]
        have hu0 : 0 ≤ u := by linarith only [hLo,hL,hV0]
        have hs : u^2<R^2 := by
          apply lt_of_mul_lt_mul_left _ hH.le
          linarith only [hu.2,hRsq]
        exact ⟨hLo, (sq_lt_sq₀ hu0 hR).mp hs⟩
      · intro hu
        have hLo : L+v<u := hu.1
        have hu0 : 0 ≤ u := by linarith only [hLo,hL,hV0]
        have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hu0 hR).mpr hu.2) hH
        constructor <;> linarith only [hLo,hs,hRsq]
    change (∫ u : ℝ, if L < u-v ∧ H*u^2+D*v^2 < 1 then max 0 v else 0) =
      v * max 0 (R - (L+v))
    calc
      _ = ∫ u in Ioo (L+v) R, v := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : u ∈ Ioo (L+v) R
        · rw [ite_eq_left ((hPred u).mpr hu), indicator_of_mem hu, max_eq_right hV0.le]
        · rw [ite_eq_right (fun hp => hu ((hPred u).mp hp)), indicator_of_notMem hu]
      _ = _ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal']
        simp only [smul_eq_mul]
        rw [mul_comm, max_comm]
  · rw [ite_eq_right hv]
    by_cases hV0 : 0 < v
    · have hδv : δ ≤ v := le_of_not_gt (fun hl => hv ⟨hV0, hl⟩)
      suffices hEmpty : ∀ u : ℝ, ¬ (L<u-v ∧ H*u^2+D*v^2<1) by
        simp only [hEmpty, ite_false, integral_zero]
      intro u hu
      have hbu : b < u := by dsimp [L] at hu; linarith only [hδv, hu.1]
      have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hb.le (hb.le.trans hbu.le)).2 hbu) hH
      nlinarith only [hs, hbsq, hu.2, mul_nonneg hD.le (sq_nonneg v)]
    · simp only [max_eq_left (le_of_not_gt hV0), ite_self, integral_zero]


private theorem positive_cap_integral {H D δ : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hδ : 0 ≤ δ) (hδb : δ ≤ 1/√H) (hδD : D * δ^2 ≤ 1) :
    let b := 1/√H
    let L := b - δ
    (∫ z : ℝ × ℝ, if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2 < 1 then max 0 z.2 else 0) =
      ∫ v in (0:ℝ)..δ, v * max 0 (b * √(1-D*v^2) - (L+v)) := by
  intro b L
  let f (z : ℝ × ℝ) := if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2 < 1 then max 0 z.2 else 0
  have hfM : Measurable f := by
    have hc : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
    have he : Measurable (fun z : ℝ × ℝ => H*z.1^2+D*z.2^2) := by fun_prop
    exact Measurable.ite ((measurableSet_lt measurable_const hc).inter
      (measurableSet_lt he measurable_const)) (by fun_prop) measurable_const
  have hf : Integrable f volume := by
    apply (weighted_ellipse_integral hH hD).1.mono' hfM.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases he : H*z.1^2+D*z.2^2<1
    · by_cases hp : L<z.1-z.2
      · have hmax : 0 ≤ max 0 z.2 := le_max_left _ _
        simp only [f,he,hp,and_self,ite_true,Real.norm_eq_abs,abs_of_nonneg hmax]
        exact max_le (abs_nonneg _) (le_abs_self _)
      · simp [f,he,hp]
    · simp [f,he]
  change (∫ z, f z ∂ (volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm f hf, intervalIntegral.integral_of_le hδ, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (∫ u : ℝ, if L < u-v ∧ H*u^2+D*v^2 < 1 then max 0 v else 0) = _
  rw [positive_cap_slice hH hD hδb hδD]
  by_cases hv : v ∈ Ioo (0:ℝ) δ
  · rw [ite_eq_left hv, indicator_of_mem hv]
  · rw [ite_eq_right hv, indicator_of_notMem hv]

private theorem integrated_wedge {r : ℝ} :
    (∫ v in (0:ℝ)..r, v * (r - v)) = r ^ 3 / 6 := by
  have hlin : IntervalIntegrable (fun v : ℝ => r * v) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun v : ℝ => v ^ 2) volume 0 r :=
    (continuous_id.pow 2).intervalIntegrable _ _
  calc
    (∫ v in (0:ℝ)..r, v * (r - v)) = ∫ v in (0:ℝ)..r, r * v - v ^ 2 := by
      congr 1
      ext v
      ring
    _ = r ^ 3 / 6 := by
      rw [intervalIntegral.integral_sub hlin hsq, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      ring

private theorem weight_width_bound {D b δ v : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hv : v ∈ Icc 0 δ) (hcap : D * δ ^ 2 ≤ 1) :
    δ - b * D * δ ^ 2 - v ≤ b * √(1 - D * v ^ 2) - (b - δ + v) ∧
      b * √(1 - D * v ^ 2) - (b - δ + v) ≤ δ - v := by
  have hsq : v ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hv.1 hv.2 2
  have ht : 0 ≤ 1 - D * v ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hsq hD.le]
  have ht1 : 1 - D * v ^ 2 ≤ 1 := by
    linarith [mul_nonneg hD.le (sq_nonneg v)]
  have hs1 : √(1 - D * v ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ht1
  have hs0 : 1 - D * v ^ 2 ≤ √(1 - D * v ^ 2) := by
    calc
      1 - D * v ^ 2 = √(1 - D * v ^ 2) ^ 2 := (Real.sq_sqrt ht).symm
      _ ≤ √(1 - D * v ^ 2) := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - D * v ^ 2))
          (sub_nonneg.mpr hs1)]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hs0 hb.le
    have hδmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hb.le hD.le)
    linarith [show b * (1 - D * v ^ 2) = b - b * D * v ^ 2 by ring]
  · linarith [mul_le_mul_of_nonneg_left hs1 hb.le]

private theorem integrated_clipped_wedge {r δ : ℝ} (hr : 0 ≤ r) (hδ : r ≤ δ) :
    (∫ v in (0:ℝ)..δ, v * max 0 (r - v)) = r ^ 3 / 6 := by
  let f : ℝ → ℝ := fun v => v * max 0 (r-v)
  have hf : Continuous f :=
    continuous_id.mul (continuous_const.max (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 r) (hf.intervalIntegrable r δ)]
  have hfirst : (∫ v in (0:ℝ)..r, f v) = r ^ 3 / 6 := by
    rw [← integrated_wedge (r := r)]
    apply intervalIntegral.integral_congr
    intro v hv
    have hvr := (uIcc_of_le hr ▸ hv).2
    simp [f, max_eq_right (sub_nonneg.mpr hvr)]
  have hsecond : (∫ v in r..δ, f v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro v hv
    have hrv := (uIcc_of_le hδ ▸ hv).1
    simp [f, max_eq_left (sub_nonpos.mpr hrv)]
  rw [hfirst, hsecond, add_zero]

private theorem positive_cap_weight_bounds {D b δ : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hcap : D * δ ^ 2 ≤ 1) (hr : 0 ≤ δ - b * D * δ ^ 2) :
    let I := ∫ v in (0:ℝ)..δ, v * max 0 (b * √(1 - D * v ^ 2) - (b - δ + v))
    (δ - b * D * δ ^ 2)^3 / 6 ≤ I ∧ I ≤ δ^3 / 6 := by
  intro I
  let r := δ - b * D * δ ^ 2
  have hrδ : r ≤ δ := sub_le_self _ (by positivity)
  have hcont (q : ℝ) : Continuous (fun v : ℝ => v * max 0 (q-v)) :=
    continuous_id.mul (continuous_const.max (continuous_const.sub continuous_id))
  have hwidth : Continuous (fun v : ℝ =>
      v * max 0 (b * √(1 - D * v ^ 2) - (b - δ + v))) := by fun_prop
  constructor
  · rw [← integrated_clipped_wedge hr hrδ]
    apply intervalIntegral.integral_mono_on hδ (hcont r |>.intervalIntegrable _ _)
      (hwidth.intervalIntegrable _ _)
    intro v hv
    exact mul_le_mul_of_nonneg_left
      (max_le_max_left _ (weight_width_bound hD hb hv hcap).1) hv.1
  · rw [← integrated_clipped_wedge hδ le_rfl]
    apply intervalIntegral.integral_mono_on hδ (hwidth.intervalIntegrable _ _)
      (hcont δ |>.intervalIntegrable _ _)
    intro v hv
    exact mul_le_mul_of_nonneg_left
      (max_le_max_left _ (weight_width_bound hD hb hv hcap).2) hv.1


private theorem clipped_weight_cubic_limit {D b : ℝ} (hD : 0 < D) (hb : 0 < b) :
    Tendsto
      (fun δ : ℝ => (∫ v in (0:ℝ)..δ, v * max 0 (b * √(1 - D * v ^ 2) - (b - δ + v)))
        / δ^3)
      (𝓝[>] (0:ℝ)) (𝓝 (1/6)) := by
  have hmin : 0 < min 1 (min (1/D) (1/(b*D))) := by positivity
  have htiny : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < min 1 (min (1/D) (1/(b*D))) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hmin)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hc : Continuous (fun δ : ℝ => (1-b*D*δ)^3/6) := by fun_prop
  have hlo : Tendsto (fun δ : ℝ => (1-b*D*δ)^3/6) (𝓝[>] (0:ℝ)) (𝓝 (1/6)) := by
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  let quotient := fun δ : ℝ =>
    (∫ v in (0:ℝ)..δ, v * max 0 (b * √(1 - D * v ^ 2) - (b - δ + v))) / δ^3
  have hBounds : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (1-b*D*δ)^3/6 ≤ quotient δ ∧ quotient δ ≤ 1/6 := by
    filter_upwards [htiny,hpos] with δ ht hδ
    rw [lt_min_iff, lt_min_iff] at ht
    have hDδ : D*δ < 1 := by
      simpa [mul_comm] using (lt_div_iff₀ hD).mp ht.2.1
    have hbδ : b*D*δ < 1 := by
      simpa [mul_comm] using (lt_div_iff₀ (mul_pos hb hD)).mp ht.2.2
    have hcap : D*δ^2 ≤ 1 := by
      rw [pow_two, ← mul_assoc]
      calc
        D*δ*δ ≤ 1*δ := mul_le_mul_of_nonneg_right hDδ.le hδ.le
        _ ≤ 1 := by simpa using ht.1.le
    have hr : 0 ≤ δ-b*D*δ^2 := by
      rw [show δ-b*D*δ^2 = δ*(1-b*D*δ) by ring]
      exact mul_nonneg hδ.le (sub_nonneg.mpr hbδ.le)
    obtain ⟨hl,hu⟩ := positive_cap_weight_bounds hD hb hδ.le hcap hr
    have hLow : ((δ-b*D*δ^2)^3/6)/δ^3 = (1-b*D*δ)^3/6 := by
      field_simp [hδ.ne']
    have hHigh : (δ^3/6)/δ^3 = (1:ℝ)/6 := by field_simp [hδ.ne']
    exact ⟨hLow ▸ div_le_div_of_nonneg_right hl (pow_nonneg hδ.le 3),
      hHigh ▸ div_le_div_of_nonneg_right hu (pow_nonneg hδ.le 3)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)


private theorem contact_profile_signed_cap_correction {H D k G δ : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hδ : 0 ≤ δ)
    (hδb : δ ≤ 1/√H) (hδD : D * δ^2 ≤ 1) :
    let b := 1/√H
    let L := b-δ
    let a := H*D/(H+D)
    let C := √(1/H+1/D)
    contactProfileMass H D k G C - contactProfileMass H D k G L -
      (16*k/(3*G*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) =
      (16*D*k/G) * (∫ v in (0:ℝ)..δ, v * max 0 (b * √(1-D*v^2) - (L+v))) := by
  intro b L a C
  have hL : 0 ≤ L := sub_nonneg.mpr hδb
  have hbC : b ≤ C := by
    dsimp only [b,C]
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div]
    exact le_add_of_nonneg_right (by positivity)
  have hLC : L ≤ C := (sub_le_self b hδ).trans hbC
  let F (z : ℝ × ℝ) := if H*z.1^2+D*z.2^2<1 then |z.2| else 0
  let s (z : ℝ × ℝ) := L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1
  let A (z : ℝ × ℝ) := if s z then |z.2| else 0
  let B (z : ℝ × ℝ) := if s z then -z.2 else 0
  let P (z : ℝ × ℝ) := if s z then max 0 z.2 else 0
  have hs : MeasurableSet {z | s z} := by
    have hc : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
    have he : Measurable (fun z : ℝ × ℝ => H*z.1^2+D*z.2^2) := by fun_prop
    exact (measurableSet_lt measurable_const hc).inter (measurableSet_lt he measurable_const)
  have hF := (weighted_ellipse_integral hH hD).1
  have hInt (w : ℝ → ℝ) (hw : Measurable w) (hbound : ∀ v, ‖w v‖ ≤ |v|) :
      Integrable (fun z : ℝ × ℝ => if s z then w z.2 else 0) volume := by
    apply hF.mono' (Measurable.ite hs (hw.comp measurable_snd) measurable_const).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    by_cases hsz : s z
    · change ‖(if s z then w z.2 else 0)‖ ≤ F z
      rw [ite_eq_left hsz]
      have he : H*z.1^2+D*z.2^2<1 := hsz.2
      simpa [F,he] using hbound z.2
    · change ‖(if s z then w z.2 else 0)‖ ≤ F z
      rw [ite_eq_right hsz, norm_zero]
      exact (by dsimp [F]; split <;> positivity)
  have hA : Integrable A volume := hInt _ (by fun_prop) (by simp)
  have hB : Integrable B volume := hInt _ (by fun_prop) (by simp)
  have hP : Integrable P volume := hInt _ (by fun_prop) fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hSplit : (∫ z, A z) = (∫ z, B z) + 2*(∫ z, P z) := by
    rw [← integral_const_mul, ← integral_add hB (hP.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : s z
    · by_cases hv : 0 ≤ z.2
      · simp only [A,B,P,hz,ite_true,abs_of_nonneg hv,max_eq_right hv]
        ring
      · have hneg : z.2 < 0 := lt_of_not_ge hv
        simp [A,B,P,hz,abs_of_neg hneg,max_eq_left hneg.le]
    · simp [A,B,P,hz]
  have hMassL : contactProfileMass H D k G L = (8*D*k/G)*((∫ z, F z)-(∫ z, A z)) := by
    rw [← integral_sub hF hA]
    change (8*D*k/G)*(∫ z : ℝ × ℝ,
      if z.1-z.2 ≤ max 0 L ∧ H*z.1^2+D*z.2^2+2*a*max 0 (-L)*(z.2-z.1)<1
        then |z.2| else 0) = _
    simp only [max_eq_right hL,max_eq_left (neg_nonpos.mpr hL),mul_zero,zero_mul,add_zero]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases he : H*z.1^2+D*z.2^2<1
    · rcases le_or_gt (z.1-z.2) L with hp | hp
      · simp [A,s,he,hp,hp.not_gt]
      · simp [A,s,he,hp,hp.not_ge]
    · simp [A,s,he]
  have hMassC : contactProfileMass H D k G C = (8*D*k/G)*(∫ z, F z) := by
    rw [contact_profile_saturates hH hD hG le_rfl,(weighted_ellipse_integral hH hD).2]
    field_simp [(Real.sqrt_pos.2 hH).ne',hG.ne',hD.ne']
    ring
  have hSigned : (∫ z, B z) =
      (2/(3*D*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) :=
    omitted_ellipse_signed_integral hH hD hL hLC
  have hPos : (∫ z, P z) = ∫ v in (0:ℝ)..δ, v * max 0 (b*√(1-D*v^2)-(L+v)) :=
    positive_cap_integral hH hD hδ hδb hδD
  rw [hMassC, hMassL, hSplit, hSigned, hPos]
  field_simp [hD.ne', hG.ne', (Real.sqrt_pos.2 (add_pos hH hD)).ne']
  ring

theorem contact_profile_sign_change_cubic_limit {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    let b := 1/√H
    let C := √(1/H+1/D)
    let a := H*D/(H+D)
    Tendsto (fun δ : ℝ =>
      (contactProfileMass H D k G C - contactProfileMass H D k G (b-δ) -
        (16*k/(3*G*√(H+D)))*(1-a*(b-δ)^2)^((3:ℝ)/2))/δ^3)
      (𝓝[>] (0:ℝ)) (𝓝 (8*D*k/(3*G))) := by
  intro b C a
  have hb : 0 < b := by dsimp [b]; positivity
  have hsmall : 0 < min b (min 1 (1/D)) := by positivity
  have hNear : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < min b (min 1 (1/D)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hsmall)
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hconst : (16*D*k/G)*(1/6) = 8*D*k/(3*G) := by
    field_simp [hG.ne']
    ring
  rw [← hconst]
  apply ((clipped_weight_cubic_limit hD hb).const_mul (16*D*k/G)).congr'
  filter_upwards [hNear,hPos] with δ ht hδ
  rw [lt_min_iff, lt_min_iff] at ht
  have hDδ : D*δ < 1 := by
    simpa [mul_comm] using (lt_div_iff₀ hD).mp ht.2.2
  have hcap : D*δ^2 ≤ 1 := by
    rw [pow_two, ← mul_assoc]
    calc
      D*δ*δ ≤ 1*δ := mul_le_mul_of_nonneg_right hDδ.le hδ.le
      _ ≤ 1 := by simpa using ht.2.1.le
  rw [contact_profile_signed_cap_correction hH hD hG hδ.le ht.1.le hcap]
  exact (mul_div_assoc (16*D*k/G)
    (∫ v in (0:ℝ)..δ, v * max 0 (b*√(1-D*v^2)-(b-δ+v))) (δ^3)).symm


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange
