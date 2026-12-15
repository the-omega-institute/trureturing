/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseExactCorrection
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseExactCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact positive-height correction to the signed ellipse cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set MeasureTheory
open scoped Interval

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess

private def positiveCutHeight (H D L : ℝ) : ℝ :=
  (√(H+D-H*D*L^2)-H*L)/(H+D)

private theorem positiveCutHeight_spec {H D L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) :
    0 ≤ positiveCutHeight H D L ∧
      H*(L+positiveCutHeight H D L)^2 + D*(positiveCutHeight H D L)^2 = 1 := by
  let B := H+D
  let R := H+D-H*D*L^2
  let V := positiveCutHeight H D L
  have hB : 0 < B := add_pos hH hD
  have hb : H*(1/√H)^2 = 1 := by
    rw [div_pow, Real.sq_sqrt hH.le, one_pow]
    field_simp [hH.ne']
  have hHL : H*L^2 ≤ 1 := by
    rw [← hb]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hupper 2) hH.le
  have hsq : (H*L)^2 ≤ R := by
    have hmul := mul_le_mul_of_nonneg_left hHL hB.le
    dsimp [B,R] at *
    nlinarith only [hmul]
  have hR : 0 ≤ R := (sq_nonneg _).trans hsq
  have hV : 0 ≤ V := by
    have hs : H*L ≤ √R := by
      apply (sq_le_sq₀ (mul_nonneg hH.le hL) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt hR]
    exact div_nonneg (sub_nonneg.mpr hs) hB.le
  have heq : B*V+H*L=√R := by
    change B*((√R-H*L)/B)+H*L=√R
    field_simp [hB.ne']
    ring
  have hroot : (B*V+H*L)^2=R := by rw [heq, Real.sq_sqrt hR]
  have hfact : B*(H*(L+V)^2+D*V^2-1)=(B*V+H*L)^2-R := by
    dsimp [B,R]
    ring
  have hv := (mul_eq_zero.mp (hfact.trans (sub_eq_zero.mpr hroot))).resolve_left hB.ne'
  exact ⟨hV, sub_eq_zero.mp hv⟩

private theorem positiveCutHeight_iff {H D L v : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) (hv : 0 < v) :
    H*(L+v)^2+D*v^2 < 1 ↔ v < positiveCutHeight H D L := by
  let V := positiveCutHeight H D L
  obtain ⟨hV,hroot⟩ := positiveCutHeight_spec hH hD hL hupper
  have mono : StrictMonoOn (fun x : ℝ => H*(L+x)^2+D*x^2) (Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hxy' : L+x < L+y := add_lt_add_right hxy L
    have hA := mul_lt_mul_of_pos_left
      ((sq_lt_sq₀ (add_nonneg hL hx0) (add_nonneg hL hy)).mpr hxy') hH
    have hB := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).mpr hxy) hD
    exact add_lt_add hA hB
  rw [← hroot]
  exact mono.lt_iff_lt hv.le hV

private theorem weighted_positive_slice {H D L v : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) :
    let V := positiveCutHeight H D L
    (∫ u : ℝ, if L < u-v ∧ H*u^2+D*v^2<1 then max 0 v else 0) =
      if v ∈ Ioo 0 V then v*(√((1-D*v^2)/H)-(L+v)) else 0 := by
  intro V
  by_cases ho : v ∈ Ioo 0 V
  · have hv := ho.1
    have hcut := (positiveCutHeight_iff hH hD hL hupper hv).mpr ho.2
    have hp : 0 ≤ 1-D*v^2 := by
      linarith only [hcut,mul_nonneg hH.le (sq_nonneg (L+v))]
    let R := √((1-D*v^2)/H)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hRsq : H*R^2 = 1-D*v^2 := by
      dsimp only [R]
      rw [Real.sq_sqrt (div_nonneg hp hH.le)]
      field_simp [hH.ne']
    have hPred (u : ℝ) :
        (L<u-v ∧ H*u^2+D*v^2<1) ↔ u ∈ Ioo (L+v) R := by
      constructor
      · intro hu
        have hlo : L+v<u := by linarith only [hu.1]
        have hu0 : 0 ≤ u := by linarith only [hlo,hL,hv]
        have hs : u^2<R^2 := by
          apply lt_of_mul_lt_mul_left _ hH.le
          linarith only [hu.2,hRsq]
        exact ⟨hlo, (sq_lt_sq₀ hu0 hR).mp hs⟩
      · intro hu
        have hlo : L+v<u := hu.1
        have hu0 : 0 ≤ u := by linarith only [hlo,hL,hv]
        have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hu0 hR).mpr hu.2) hH
        constructor <;> linarith only [hlo,hs,hRsq]
    rw [ite_eq_left ho]
    calc
      _ = ∫ u in Ioo (L+v) R, v := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hmem : u ∈ Ioo (L+v) R
        · rw [ite_eq_left ((hPred u).mpr hmem), indicator_of_mem hmem, max_eq_right hv.le]
        · rw [ite_eq_right (fun h => hmem ((hPred u).mp h)), indicator_of_notMem hmem]
      _ = _ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal']
        have hwidth : 0 ≤ R-(L+v) := by
          apply sub_nonneg.mpr
          apply (sq_le_sq₀ (add_nonneg hL hv.le) hR).mp
          exact le_of_lt (lt_of_mul_lt_mul_left (by linarith only [hRsq,hcut]) hH.le)
        rw [max_eq_left hwidth, smul_eq_mul, mul_comm]
  · rw [ite_eq_right ho]
    by_cases hv : 0 < v
    · suffices hempty : ∀ u : ℝ, ¬ (L<u-v ∧ H*u^2+D*v^2<1) by
        simp only [hempty, ite_false, integral_zero]
      intro u hu
      have hlo : L+v<u := by linarith only [hu.1]
      have hu0 : 0 ≤ u := by linarith only [hlo,hL,hv]
      have hs := mul_lt_mul_of_pos_left ((sq_lt_sq₀ (add_nonneg hL hv.le) hu0).mpr hlo) hH
      exact ho ⟨hv, (positiveCutHeight_iff hH hD hL hupper hv).mp (by linarith only [hs,hu.2])⟩
    · simp only [max_eq_left (le_of_not_gt hv), ite_self, integral_zero]

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit

private theorem integral_positive_weight {H D L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) :
    let b := 1/√H
    let V := positiveCutHeight H D L
    (∫ v in (0:ℝ)..V, v*(√((1-D*v^2)/H)-(L+v))) =
      b*(1-(1-D*V^2)^((3:ℝ)/2))/(3*D) - L*V^2/2 - V^3/3 := by
  intro b V
  let C := 1/√D
  obtain ⟨hV,hroot⟩ := positiveCutHeight_spec hH hD hL hupper
  have hC : 0 ≤ C := by positivity
  have hC2 : D*C^2 = 1 := by
    dsimp [C]
    rw [div_pow, Real.sq_sqrt hD.le, one_pow]
    field_simp [hD.ne']
  have hVC : V ≤ C := by
    apply (sq_le_sq₀ hV hC).mp
    apply le_of_mul_le_mul_left _ hD
    linarith only [hroot, hC2, mul_nonneg hH.le (sq_nonneg (L+V))]
  let f (v : ℝ) := v*√(1-D*v^2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hEval : (∫ v in (0:ℝ)..V, f v) = (1-(1-D*V^2)^((3:ℝ)/2))/(3*D) := by
    have hAll := integral_ellipse_cap_profile (L := 0) hD hC le_rfl hC2
    have hTail := integral_ellipse_cap_profile hD hVC hV hC2
    change (∫ v in (0:ℝ)..C, f v) = _ at hAll
    change (∫ v in V..C, f v) = _ at hTail
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 V) (hf.intervalIntegrable V C), hTail] at hAll
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, Real.one_rpow] at hAll
    linear_combination hAll
  have hLin : Continuous (fun v : ℝ => L*v) := continuous_const.mul continuous_id
  have hSq : Continuous (fun v : ℝ => v^2) := continuous_id.pow 2
  have h0 : (∫ v in (0:ℝ)..V, v*(√((1-D*v^2)/H)-(L+v))) =
      (∫ v in (0:ℝ)..V, b*f v-L*v-v^2) := by
    congr 1
    ext v
    rw [Real.sqrt_div' _ hH.le]
    dsimp [b,f]
    ring
  have hbf : Continuous (fun v : ℝ => b*f v) := continuous_const.mul hf
  have hbflin : IntervalIntegrable (fun v : ℝ => b*f v-L*v) volume 0 V :=
    (hbf.sub hLin).intervalIntegrable _ _
  rw [h0, intervalIntegral.integral_sub hbflin (hSq.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hbf.intervalIntegrable _ _) (hLin.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hEval, integral_id, integral_pow]
  ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess

private theorem integrate_positive_cap_exact {H D L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) :
    let V := positiveCutHeight H D L
    (∫ z : ℝ × ℝ, if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2 < 1 then max 0 z.2 else 0) =
      (1/√H)*(1-(1-D*V^2)^((3:ℝ)/2))/(3*D) - L*V^2/2 - V^3/3 := by
  intro V
  obtain ⟨hV,_⟩ := positiveCutHeight_spec hH hD hL hupper
  let f (z : ℝ × ℝ) := if L < z.1-z.2 ∧ H*z.1^2+D*z.2^2 < 1 then max 0 z.2 else 0
  have hfM : Measurable f := by
    have hc : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
    have he : Measurable (fun z : ℝ × ℝ => H*z.1^2+D*z.2^2) := by fun_prop
    exact Measurable.ite ((measurableSet_lt measurable_const hc).inter
      (measurableSet_lt he measurable_const)) (by fun_prop) measurable_const
  have hf : Integrable f volume := by
    apply (weighted_ellipse_integral hH hD).1.mono' hfM.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    by_cases he : H*z.1^2+D*z.2^2<1
    · by_cases hp : L<z.1-z.2
      · have hmax : 0 ≤ max 0 z.2 := le_max_left _ _
        simp only [f,he,hp,and_self,ite_true,Real.norm_eq_abs,abs_of_nonneg hmax]
        exact max_le (abs_nonneg _) (le_abs_self _)
      · simp [f,he,hp]
    · simp [f,he]
  change (∫ z, f z ∂ (volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm f hf, ← integral_positive_weight hH hD hL hupper,
    intervalIntegral.integral_of_le hV, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (∫ u : ℝ, if L < u-v ∧ H*u^2+D*v^2 < 1 then max 0 v else 0) = _
  rw [weighted_positive_slice hH hD hL hupper]
  by_cases hv : v ∈ Ioo (0:ℝ) V
  · rw [ite_eq_left hv, indicator_of_mem hv]
  · rw [ite_eq_right hv, indicator_of_notMem hv]

/-- The exact correction for a nonnegative cut below the weight sign change. -/
theorem contact_profile_exact_positive_correction {H D k G L : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    (hL : 0 ≤ L) (hupper : L ≤ 1/√H) :
    let b := 1/√H
    let V := (√(H+D-H*D*L^2)-H*L)/(H+D)
    let a := H*D/(H+D)
    let C := √(1/H+1/D)
    contactProfileMass H D k G C - contactProfileMass H D k G L -
      (16*k/(3*G*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) =
      (16*D*k/G)*(b*(1-(1-D*V^2)^((3:ℝ)/2))/(3*D) - L*V^2/2 - V^3/3) := by
  intro b V a C
  have hbC : 1/√H ≤ C := by
    dsimp only [C]
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div]
    exact le_add_of_nonneg_right (by positivity)
  have hLC : L ≤ C := hupper.trans hbC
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
  have hPos : (∫ z, P z) = b*(1-(1-D*V^2)^((3:ℝ)/2))/(3*D) - L*V^2/2 - V^3/3 :=
    integrate_positive_cap_exact hH hD hL hupper
  rw [hMassC,hMassL,hSplit,hSigned,hPos]
  field_simp [hD.ne',hG.ne',(Real.sqrt_pos.2 (add_pos hH hD)).ne']
  ring

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection
