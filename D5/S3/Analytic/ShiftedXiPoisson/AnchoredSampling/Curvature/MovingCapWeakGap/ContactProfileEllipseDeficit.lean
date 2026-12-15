/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact weighted ellipse deficit and approach to saturation. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactProfileEllipseDeficit

noncomputable section

private theorem integral_ellipse_cap_profile {a L C : ℝ}
    (ha : 0 < a) (hLC : L ≤ C) (hL : 0 ≤ L) (hC : a*C^2 = 1) :
    (∫ p in L..C, p*√(1-a*p^2)) =
      (1-a*L^2)^((3:ℝ)/2)/(3*a) := by
  let F (p : ℝ) := -(1-a*p^2)^((3:ℝ)/2)/(3*a)
  have hDeriv (p : ℝ) (hp : p ∈ Icc L C) :
      HasDerivAt F (p*√(1-a*p^2)) p := by
    have hP0 : 0 ≤ p := hL.trans hp.1
    have hE : 0 ≤ 1-a*p^2 := by
      have hProd := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hP0 hp.2 2) ha.le
      linarith only [hProd,hC]
    have hPow : HasDerivAt (fun r : ℝ => r^2) (2*p) p := by
      simpa using hasDerivAt_pow 2 p
    have hEnergy := (hPow.const_mul a).const_sub 1
    have hF := ((hEnergy.rpow_const (p := (3:ℝ)/2) (Or.inr (by norm_num))).neg).div_const (3*a)
    convert hF using 1
    norm_num [show (3:ℝ)/2-1 = 1/2 by norm_num,Real.sqrt_eq_rpow]
    field_simp [ha.ne']
  have f_cont : Continuous (fun p : ℝ => p*√(1-a*p^2)) := by fun_prop
  have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p hp => hDeriv p (by simpa only [uIcc_of_le hLC] using hp))
    (f_cont.intervalIntegrable L C)
  change _ = F C-F L at hEval
  rw [hEval]
  simp only [F,hC,sub_self,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0),
    neg_zero,zero_div,zero_sub,neg_div,neg_neg]


private def ellipseCapChart (m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1+(z.2-m*z.1),z.2-m*z.1)

private theorem ellipse_cap_chart_measurePreserving (m : ℝ) :
    MeasurePreserving (ellipseCapChart m) volume volume := by
  have hShear : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2-m*z.1))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    apply MeasurePreserving.skew_product (g := fun p x : ℝ => x-m*p) (MeasurePreserving.id volume)
    · fun_prop
    · exact Filter.Eventually.of_forall fun p => by
        simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-(m*p))
  exact (measurePreserving_add_prod (volume : Measure ℝ) volume).comp hShear

private theorem ellipse_cap_chart_energy {H D : ℝ} (hHD : H+D ≠ 0) (z : ℝ × ℝ) :
    H*(ellipseCapChart (H/(H+D)) z).1^2+D*(ellipseCapChart (H/(H+D)) z).2^2 =
      (H*D/(H+D))*z.1^2+(H+D)*z.2^2 := by
  simp only [ellipseCapChart]
  field_simp [hHD]
  ring

private theorem omitted_ellipse_v_neg {H D L u v : ℝ} (hH : 0 < H) (hD : 0 ≤ D)
    (hL : 1/√H ≤ L) (hP : L < u-v) (he : H*u^2+D*v^2 < 1) :
    v < 0 := by
  by_contra! hn
  have hu : 1/√H < u := by linarith only [hL,hP,hn]
  have hHs : 0 < √H := Real.sqrt_pos.2 hH
  have hT : 1 < u*√H := (div_lt_iff₀ hHs).1 hu
  have hTsub : 0 < (u*√H-1)*(u*√H+1) := mul_pos (sub_pos.mpr hT) (by linarith)
  have hX : (u*√H)^2 = H*u^2 := by rw [mul_pow,Real.sq_sqrt hH.le]; ring
  nlinarith only [hTsub,hX,he,mul_nonneg hD (sq_nonneg v)]

private theorem affine_symmetric_interval_integral {r c : ℝ} (hr : 0 ≤ r) :
    (∫ x in Ioo (-r) r, (c-x)) = 2*c*r := by
  have hOrder : -r ≤ r := by linarith
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hOrder]
  have hx : IntervalIntegrable (fun x : ℝ => x) volume (-r) r :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hx,
    intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  ring


private theorem ellipse_cap_slice {a B m L C p : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hL : 0 ≤ L) (hC : a*C^2 = 1)
    (hC0 : 0 < C) :
    (∫ x : ℝ, if L<p ∧ a*p^2+B*x^2<1 then m*p-x else 0) =
      if p ∈ Ioo L C then 2*m*p*√((1-a*p^2)/B) else 0 := by
  by_cases hp : p ∈ Ioo L C
  · have hp' : 0 ≤ p := hL.trans hp.1.le
    have hpc : p < C := hp.2
    have haP : 0 < 1-a*p^2 := by
      have hS := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hpc : p^2 < C^2) ha
      linarith only [hC,hS]
    let r := √((1-a*p^2)/B)
    have hr : 0 < r := Real.sqrt_pos.2 (div_pos haP hB)
    have hr2 : r^2 = (1-a*p^2)/B := Real.sq_sqrt (div_pos haP hB).le
    rw [ite_eq_left hp, mul_assoc 2 m p,← affine_symmetric_interval_integral (c := m*p) hr.le,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hPred : (L<p ∧ a*p^2+B*x^2<1) ↔ x ∈ Ioo (-r) r := by
      have he : a*p^2+B*x^2 < 1 ↔ x^2 < r^2 := by
        rw [hr2,lt_div_iff₀ hB]
        constructor <;> intro h <;> linarith only [h,mul_comm B (x^2)]
      rw [he]
      simp only [hp.1,true_and]
      exact sq_lt_sq.trans
        (by rw [abs_of_pos hr]; exact abs_lt)
    dsimp only
    by_cases h : x ∈ Ioo (-r) r
    · rw [ite_eq_left (hPred.mpr h),indicator_of_mem h]
    · rw [ite_eq_right (fun he => h (hPred.mp he)),indicator_of_notMem h]
  · rw [ite_eq_right hp]
    suffices hEmpty : ∀ x : ℝ, ¬ (L<p ∧ a*p^2+B*x^2<1) by
      simp only [hEmpty,ite_false,integral_zero]
    intro x hx
    have hp' : 0 ≤ p := hL.trans hx.1.le
    have hge : C ≤ p := le_of_not_gt (fun h => hp ⟨hx.1,h⟩)
    have hAu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0.le hge 2) ha.le
    nlinarith only [hx.2,hAu,hC,mul_nonneg hB.le (sq_nonneg x)]


private theorem omitted_ellipse_integral {H D L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 1/√H ≤ L) (hU : L ≤ √(1/H+1/D)) :
    let a := H*D/(H+D)
    (∫ z : ℝ × ℝ, if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1 then |z.2| else 0) =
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
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 1/√H).trans hL
  let f (z : ℝ × ℝ) := if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1 then |z.2| else 0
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
      · simp only [f,hp,hz,and_self,ite_true,Real.norm_eq_abs,abs_abs,le_refl]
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
    by_cases hz : L < z.1 ∧ a*z.1^2+B*z.2^2<1
    · have hn := omitted_ellipse_v_neg hH hD.le hL (hDiff ▸ hz.1)
        (hEnergy ▸ hz.2)
      rw [ite_eq_left hz,ite_eq_left hz,abs_of_neg hn]
      simp only [T,ellipseCapChart,neg_sub]
    · rw [ite_eq_right hz,ite_eq_right hz]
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


/-- The omitted cap has an explicit weighted mass when its second coordinate has fixed sign. -/
theorem contact_profile_ellipse_deficit {H D k G L : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    (hL : 1/√H ≤ L) (hU : L ≤ √(1/H+1/D)) :
    let C := √(1/H+1/D)
    let a := H*D/(H+D)
    contactProfileMass H D k G C-contactProfileMass H D k G L =
      (16*k/(3*G*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) := by
  intro C a
  let f (z : ℝ × ℝ) := if H*z.1^2+D*z.2^2<1 then |z.2| else 0
  let g (z : ℝ × ℝ) := if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2<1 then |z.2| else 0
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 1/√H).trans hL
  have hf : Integrable f volume := (weighted_ellipse_integral hH hD).1
  have hgM : Measurable g := by
    have hCut : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
    have hEnergy : Measurable (fun z : ℝ × ℝ => H*z.1^2+D*z.2^2) := by fun_prop
    exact Measurable.ite
      ((measurableSet_lt measurable_const hCut).inter
        (measurableSet_lt hEnergy measurable_const)) (by fun_prop) measurable_const
  have hg : Integrable g volume := by
    refine hf.mono' hgM.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases he : H*z.1^2+D*z.2^2<1 <;> by_cases hp : L < z.1-z.2
    all_goals simp [f,g,he,hp,abs_nonneg]
  have hLmass : contactProfileMass H D k G L = (8*D*k/G)*(∫ z, f z-g z) := by
    change (8*D*k/G)*(∫ z : ℝ × ℝ, if z.1-z.2 ≤ max 0 L ∧
      H*z.1^2+D*z.2^2+2*a*max 0 (-L)*(z.2-z.1)<1 then |z.2| else 0) = _
    simp only [max_eq_right hL0,max_eq_left (neg_nonpos.mpr hL0),mul_zero,zero_mul,add_zero]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases he : H*z.1^2+D*z.2^2<1
    · rcases le_or_gt (z.1-z.2) L with hp | hp
      · simp [f,g,he,hp,hp.not_gt]
      · simp [f,g,he,hp,hp.not_ge]
    · simp [f,g,he]
  have hCmass : contactProfileMass H D k G C = (8*D*k/G)*(∫ z, f z) := by
    rw [contact_profile_saturates hH hD hG le_rfl,(weighted_ellipse_integral hH hD).2]
    field_simp [(Real.sqrt_pos.2 hH).ne',hG.ne',hD.ne']
    ring
  rw [hCmass,hLmass,integral_sub hf hg]
  have hGInt : (∫ z, g z) = (2/(3*D*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) :=
    omitted_ellipse_integral hH hD hL hU
  rw [hGInt]
  field_simp [hD.ne',hG.ne',(Real.sqrt_pos.2 (add_pos hH hD)).ne']
  ring


/-- The profile approaches the full ellipse plateau with exponent three halves. -/
theorem contact_profile_ellipse_deficit_limit {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    let C := √(1/H+1/D)
    Tendsto (fun e : ℝ =>
      (contactProfileMass H D k G C-contactProfileMass H D k G (C-e))/e^((3:ℝ)/2))
      (𝓝[>] (0:ℝ)) (𝓝 ((16*k/(3*G*√(H+D)))*(2/C)^((3:ℝ)/2))) := by
  intro C
  let a := H*D/(H+D)
  let B := 16*k/(3*G*√(H+D))
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hC2 : C^2 = 1/H+1/D := Real.sq_sqrt (by positivity)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : a*C^2 = 1 := by
    rw [hC2]
    dsimp only [a]
    field_simp [hH.ne',hD.ne',(add_pos hH hD).ne']
    ring
  have hScale : 1/√H < C := by
    rw [one_div, ← Real.sqrt_inv]
    dsimp only [C]
    simpa only [one_div] using
      (Real.sqrt_lt_sqrt (x := 1/H) (y := 1/H+1/D) (by positivity)
        (lt_add_of_pos_right _ (by positivity)))
  have hA : a*(2*C-0) = 2/C := by
    field_simp [hC0.ne']
    linear_combination 2*hC
  have hc : Continuous (fun e : ℝ => B*(a*(2*C-e))^((3:ℝ)/2)) := by
    apply continuous_const.mul
    exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3:ℝ)/2)).comp (by fun_prop)
  have hLim : Tendsto (fun e : ℝ => B*(a*(2*C-e))^((3:ℝ)/2))
      (𝓝[>] 0) (𝓝 (B*(2/C)^((3:ℝ)/2))) := by
    rw [← hA]
    exact hc.continuousAt.continuousWithinAt
  apply hLim.congr'
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < C-1/√H :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hScale))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hpos,hsmall] with e he hsmall
  have hLower : 1/√H ≤ C-e := by linarith only [hsmall]
  have hUpper : C-e ≤ C := by linarith only [he]
  have heC : 0 ≤ a*(2*C-e) := by
    have hb : 0 ≤ 1/√H := by positivity
    exact mul_nonneg ha.le (by linarith only [hsmall,hC0,hb])
  have hEq : 1-a*(C-e)^2 = e*(a*(2*C-e)) := by linear_combination -hC
  rw [contact_profile_ellipse_deficit hH hD hG hLower hUpper,hEq,Real.mul_rpow he.le heC]
  change B*(a*(2*C-e))^((3:ℝ)/2) =
    B*(e^((3:ℝ)/2)*(a*(2*C-e))^((3:ℝ)/2))/e^((3:ℝ)/2)
  field_simp [(Real.rpow_pos_of_pos he ((3:ℝ)/2)).ne']

end

end ContactProfileEllipseDeficit
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
