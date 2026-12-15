/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess
   generality: I
   mirror-B: auto
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The small-excess asymptote of the fixed-excess disagreement coefficient. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess

private theorem radial_excess_factor {A B k r : ℝ} (_hk : k ≠ 0) (hr : r ≠ 0)
    (hBalance : 2*A*k^5 = 3*B) :
    A*(r^2-k^2)+B/r^3-B/k^3 =
      A*(r-k)^2*(1+(6*k*r^2+4*k^2*r+2*k^3)/(3*r^3)) := by
  have hB : B = 2*A*k^5/3 := by linarith only [hBalance]
  rw [hB]
  field_simp [_hk, hr]
  ring

private theorem radial_excess_ge {A B k r : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hr : 0 < r) (hBalance : 2*A*k^5 = 3*B) :
    A*(r-k)^2 ≤ A*(r^2-k^2)+B/r^3-B/k^3 := by
  rw [radial_excess_factor hk.ne' hr.ne' hBalance]
  apply le_mul_of_one_le_right (by positivity)
  exact le_add_of_nonneg_right (by positivity)

private theorem radial_shape_limit {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun r : ℝ => 1+(6*k*r^2+4*k^2*r+2*k^3)/(3*r^3))
      (nhds k) (nhds 5) := by
  have hCont : ContinuousAt (fun r : ℝ => 1+(6*k*r^2+4*k^2*r+2*k^3)/(3*r^3)) k := by
    fun_prop (disch := positivity)
  have hExact : (1+(6*k*k^2+4*k^2*k+2*k^3)/(3*k^3) : ℝ) = 5 := by
    field_simp
    ring
  simpa only [hExact] using hCont.tendsto

open Set MeasureTheory
open scoped MeasureTheory

private theorem abs_integral_symmetric {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in -R..R, |x|) = R^2 := by
  have hCont : Continuous (fun x : ℝ => |x|) := continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (-R) 0) (hCont.intervalIntegrable 0 R)]
  have hLeft : (∫ x in -R..0, |x|) = ∫ x in 0..R, x := by
    have hSymm : (∫ x in 0..R, |(-x : ℝ)|) = ∫ x in -R..0, |x| := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg (fun x : ℝ => |x|) (a := 0) (b := R)
    rw [← hSymm]
    apply intervalIntegral.integral_congr
    intro x hx
    change |(-x : ℝ)| = x
    rw [abs_neg, abs_of_nonneg]
    have h := (uIcc_of_le hR ▸ hx : x ∈ Icc 0 R)
    exact h.1
  have hRight : (∫ x in 0..R, |x|) = ∫ x in 0..R, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [abs_of_nonneg]
    have h := (uIcc_of_le hR ▸ hx : x ∈ Icc 0 R)
    exact h.1
  rw [hLeft,hRight,integral_id]
  ring

private theorem interval_ellipse_integral {H L : ℝ}
    (hUnit : H*L^2 = 1) :
    (∫ x in -L..L, (1-H*x^2)) = 4*L/3 := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-L) L)
    ((by fun_prop : Continuous (fun x : ℝ => H*x^2)).intervalIntegrable (-L) L)]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
  simp only [smul_eq_mul]
  nlinarith only [congrArg (fun y : ℝ => y*L) hUnit]

private theorem weighted_slice_integral {D s : ℝ} (hD : 0 < D) :
    (∫ v : ℝ, if D*v^2 < s then |v| else 0) = max (s/D) 0 := by
  by_cases hs : 0 < s
  · let R := Real.sqrt (s/D)
    have hR : 0 < R := Real.sqrt_pos.2 (div_pos hs hD)
    have hR2 : R^2 = s/D := Real.sq_sqrt (div_nonneg hs.le hD.le)
    have hSet : {v : ℝ | D*v^2 < s} = Ioo (-R) R := by
      ext v
      change D*v^2 < s ↔ -R < v ∧ v < R
      rw [mul_comm, ← lt_div_iff₀ hD, ← hR2, sq_lt_sq,
        abs_of_nonneg hR.le, abs_lt]
    change (∫ v : ℝ, ({v : ℝ | D*v^2 < s} : Set ℝ).indicator (fun v => |v|) v) = _
    rw [hSet, integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hR]),
      abs_integral_symmetric hR.le, hR2, max_eq_left (div_nonneg hs.le hD.le)]
  · have hNo (v : ℝ) : ¬ D*v^2 < s :=
      not_lt_of_ge ((le_of_not_gt hs).trans (mul_nonneg hD.le (sq_nonneg v)))
    simp [hNo, max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) hD.le)]

set_option maxHeartbeats 500000 in
private theorem weighted_ellipse_integral {H D : ℝ} (hH : 0 < H) (hD : 0 < D) :
    Integrable (fun z : ℝ × ℝ => if H*z.1^2+D*z.2^2 < 1 then |z.2| else 0) volume ∧
    (∫ z : ℝ × ℝ, if H*z.1^2+D*z.2^2 < 1 then |z.2| else 0) =
      4/(3*D*Real.sqrt H) := by
  let L := 1/Real.sqrt H
  let M := 1/Real.sqrt D
  have hSqrtH : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  have hSqrtD : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hL : 0 < L := one_div_pos.mpr hSqrtH
  have hM : 0 < M := one_div_pos.mpr hSqrtD
  have hL2 : L^2 = 1/H := by
    simp only [L,div_pow,one_pow,Real.sq_sqrt hH.le]
  have hM2 : M^2 = 1/D := by
    simp only [M,div_pow,one_pow,Real.sq_sqrt hD.le]
  let E : Set (ℝ × ℝ) := {z | H*z.1^2+D*z.2^2 < 1}
  let f (z : ℝ × ℝ) : ℝ := E.indicator (fun z => |z.2|) z
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
  have hf : Measurable f := (continuous_abs.comp continuous_snd).measurable.indicator hE
  let V : Set (ℝ × ℝ) := Metric.ball (0,0) (max L M)
  have hDomOn : IntegrableOn (fun _ : ℝ × ℝ => M) V volume :=
    integrableOn_const (measure_ball_ne_top (x := (0,0)) (r := max L M))
  have hfInt : Integrable f volume := by
    apply (hDomOn.integrable_indicator Metric.isOpen_ball.measurableSet).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ E
      · have h : H*z.1^2+D*z.2^2 < 1 := hz
        have hBounds : |z.1| < L ∧ |z.2| < M := by
          constructor
          · rw [← abs_of_pos hL, ← sq_lt_sq, hL2, lt_div_iff₀ hH, mul_comm]
            nlinarith only [h,mul_nonneg hD.le (sq_nonneg z.2)]
          · rw [← abs_of_pos hM, ← sq_lt_sq, hM2, lt_div_iff₀ hD, mul_comm]
            nlinarith only [h,mul_nonneg hH.le (sq_nonneg z.1)]
        have hV : z ∈ V := by
          dsimp only [V]
          rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
          exact max_lt (hBounds.1.trans_le (le_max_left _ _)) (hBounds.2.trans_le (le_max_right _ _))
        dsimp only [f]
        rw [indicator_of_mem hz,indicator_of_mem hV,Real.norm_eq_abs,abs_abs]
        exact hBounds.2.le
      · dsimp only [f]
        rw [indicator_of_notMem hz,norm_zero]
        by_cases hV : z ∈ V <;> simp [hV, hM.le]
  refine ⟨hfInt,?_⟩
  change (∫ z, f z ∂(volume.prod volume)) = _
  rw [integral_prod f hfInt]
  have hSlice (u : ℝ) : (∫ v, f (u,v)) = max ((1-H*u^2)/D) 0 := by
    have hEq (v : ℝ) : f (u,v) = if D*v^2 < 1-H*u^2 then |v| else 0 := by
      dsimp [f,E,indicator]
      simp only [← lt_sub_iff_add_lt']
    simp_rw [hEq]
    exact weighted_slice_integral hD
  simp_rw [hSlice]
  have hEq (u : ℝ) :
      max ((1-H*u^2)/D) 0 = (Ioo (-L) L).indicator (fun x => (1-H*x^2)/D) u := by
    have hPred : u ∈ Ioo (-L) L ↔ H*u^2 < 1 := by
      change (-L < u ∧ u < L) ↔ H*u^2 < 1
      rw [← abs_lt, ← abs_of_pos hL, ← sq_lt_sq, hL2, lt_div_iff₀ hH, mul_comm]
    by_cases hu : u ∈ Ioo (-L) L
    · rw [indicator_of_mem hu,max_eq_left (div_nonneg (sub_pos.mpr (hPred.mp hu)).le hD.le)]
    · rw [indicator_of_notMem hu,max_eq_right]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt (mt hPred.mpr hu))) hD.le
  simp_rw [hEq]
  rw [integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hL]),
    intervalIntegral.integral_div, interval_ellipse_integral]
  · dsimp [L]
    ring
  · rw [hL2,mul_one_div_cancel hH.ne']

private theorem diagonal_null :
    (volume : Measure (ℝ × ℝ)) {z | z.1 = z.2} = 0 := by
  change (volume.prod volume) {z | z.1 = z.2} = 0
  apply Measure.measure_prod_null_of_ae_null
    (measurableSet_eq_fun measurable_fst measurable_snd)
  exact Filter.Eventually.of_forall fun r => by
    have hEq : Prod.mk r ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {r} := by
      ext q
      simp [eq_comm]
    change (volume : Measure ℝ) (Prod.mk r ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
    rw [hEq,measure_singleton]

private theorem even_weighted_integral_half {f : (ℝ × ℝ) → ℝ} (hf : Integrable f volume)
    (hEven : ∀ z, f (-z) = f z) :
    (∫ z in {z : ℝ × ℝ | z.1 ≤ z.2}, f z) = (∫ z, f z)/2 := by
  let S : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hNotDiag : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using diagonal_null
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hNeg :
      (∫ z, S.indicator f (-z)) = ∫ z, S.indicator f z := by
    have hDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    simpa [hDim] using Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) (S.indicator f) (-1)
  have hSwap : (∫ z, S.indicator f (-z)) = ∫ z, Sᶜ.indicator f z := by
    apply integral_congr_ae
    filter_upwards [hNotDiag] with z hDiag
    by_cases hz : z ∈ S
    · have hnz : -z ∉ S := by
        change ¬ -z.1 ≤ -z.2
        exact not_le.mpr (neg_lt_neg (lt_of_le_of_ne hz hDiag))
      rw [indicator_of_notMem hnz, indicator_of_notMem (show z ∉ Sᶜ from not_not.mpr hz)]
    · have hnz : -z ∈ S := by
        change -z.1 ≤ -z.2
        exact neg_le_neg (le_of_lt (lt_of_not_ge hz))
      rw [indicator_of_mem hnz, indicator_of_mem (show z ∈ Sᶜ from hz),hEven]
  rw [integral_indicator hS.compl] at hSwap
  rw [integral_indicator hS] at hNeg
  have hAdd := integral_add_compl hS hf
  change (∫ z in S, f z) = _
  linarith only [hAdd, hNeg, hSwap]

private theorem weighted_half_ellipse_integral {H D : ℝ} (hH : 0 < H) (hD : 0 < D) :
    (∫ z : ℝ × ℝ, if z.1 ≤ z.2 ∧ H*z.1^2+D*z.2^2 < 1 then |z.2| else 0) =
      2/(3*D*Real.sqrt H) := by
  let f := fun z : ℝ × ℝ => if H*z.1^2+D*z.2^2 < 1 then |z.2| else 0
  let S := {z : ℝ × ℝ | z.1 ≤ z.2}
  obtain ⟨hf,hIntegral⟩ := weighted_ellipse_integral hH hD
  have hEven (z : ℝ × ℝ) : f (-z) = f z := by simp [f]
  have hHalf := even_weighted_integral_half hf hEven
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  change (∫ z in S, f z) = _ at hHalf
  rw [← integral_indicator hS, show (∫ z, f z) = _ from hIntegral] at hHalf
  have hEq (z : ℝ × ℝ) :
      (if z.1 ≤ z.2 ∧ H*z.1^2+D*z.2^2 < 1 then |z.2| else 0) = S.indicator f z := by
    by_cases hz : z.1 ≤ z.2 <;> simp [S,f,hz]
  simp_rw [hEq]
  rw [hHalf]
  ring

private theorem affine_depth_integral (f : (ℝ × ℝ) → ℝ) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    (∫ z, f z) = s^2 * ∫ z : ℝ × ℝ, f (s • z + (k,k)) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let g (z : ℝ × ℝ) := f (z+(k,k))
  have hDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hOne := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) g s
  rw [hDim,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)),smul_eq_mul] at hOne
  have hTwo : (∫ z, g z) = ∫ z, f z := by
    exact integral_add_right_eq_self (μ := volume) f (k,k)
  rw [hTwo] at hOne
  change _ = s^2 * ∫ z, g (s • z)
  rw [hOne]
  field_simp


open Filter
open scoped Topology

private noncomputable def radialFactor (k r : ℝ) :=
  1+(6*k*r^2+4*k^2*r+2*k^3)/(3*r^3)

private noncomputable def rescaledIntegrand (A D k s : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < k+s*z.1 ∧ z.1 ≤ z.2 ∧ A*z.1^2*radialFactor k (k+s*z.1)+D*z.2^2 < 1 then
    (k+s*z.1)*|z.2|
  else 0

private theorem radialFactor_ge_one {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    1 ≤ radialFactor k r := by
  unfold radialFactor
  exact le_add_of_nonneg_right (by positivity)

private theorem rescaled_support_and_bound {A D k s : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hk : 0 < k) (hs : 0 < s) (hs₁ : s < 1) (z : ℝ × ℝ) :
    let L := 1/Real.sqrt A
    let M := 1/Real.sqrt D
    ‖rescaledIntegrand A D k s z‖ ≤
      (Metric.ball (0,0) (max L M)).indicator (fun _ => (k+L)*M) z := by
  intro L M
  have hL : 0 < L := by dsimp only [L]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hL2 : L^2 = 1/A := by simp only [L,div_pow,one_pow,Real.sq_sqrt hA.le]
  have hM2 : M^2 = 1/D := by simp only [M,div_pow,one_pow,Real.sq_sqrt hD.le]
  by_cases h : 0 < k+s*z.1 ∧ z.1 ≤ z.2 ∧ A*z.1^2*radialFactor k (k+s*z.1)+D*z.2^2 < 1
  · have hP := radialFactor_ge_one hk h.1
    have hE : A*z.1^2+D*z.2^2 < 1 := by
      apply lt_of_le_of_lt _ h.2.2
      exact add_le_add_left (le_mul_of_one_le_right (show 0 ≤ A*z.1^2 by positivity) hP) _
    have hBounds : |z.1| < L ∧ |z.2| < M := by
      constructor
      · rw [← abs_of_pos hL,← sq_lt_sq,hL2,lt_div_iff₀ hA,mul_comm]
        nlinarith only [hE,mul_nonneg hD.le (sq_nonneg z.2)]
      · rw [← abs_of_pos hM,← sq_lt_sq,hM2,lt_div_iff₀ hD,mul_comm]
        nlinarith only [hE,mul_nonneg hA.le (sq_nonneg z.1)]
    have hV : z ∈ Metric.ball (0,0) (max L M) := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact max_lt (hBounds.1.trans_le (le_max_left _ _)) (hBounds.2.trans_le (le_max_right _ _))
    rw [indicator_of_mem hV,rescaledIntegrand,ite_eq_left h,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h.1.le (abs_nonneg _))]
    apply mul_le_mul _ hBounds.2.le (abs_nonneg _) (by positivity)
    have hScale : s*z.1 ≤ L :=
      (mul_le_mul_of_nonneg_left (le_abs_self z.1) hs.le).trans
        ((mul_le_of_le_one_left (abs_nonneg z.1) hs₁.le).trans hBounds.1.le)
    linarith only [hScale]
  · rw [rescaledIntegrand,ite_eq_right h,norm_zero]
    by_cases hz : z ∈ Metric.ball (0,0) (max L M)
    · rw [indicator_of_mem hz]
      positivity
    · rw [indicator_of_notMem hz]

private noncomputable def depthEnergy (A B D k : ℝ) (z : ℝ × ℝ) :=
  A*(z.1^2-k^2)+B/z.1^3-B/k^3+D*(z.2-k)^2

private noncomputable def weightedDepthIntegral (A B D k ε : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, if 0 < z.1 ∧ z.1 ≤ z.2 ∧ depthEnergy A B D k z < ε then z.1*|z.2-k| else 0

private theorem weightedDepth_rescale {A B D k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hBalance : 2*A*k^5 = 3*B) :
    weightedDepthIntegral A B D k (s^2) / s^3 = ∫ z, rescaledIntegrand A D k s z := by
  let r (z : ℝ × ℝ) := k+s*z.1
  let q (z : ℝ × ℝ) := k+s*z.2
  let f (z : ℝ × ℝ) := if 0 < z.1 ∧ z.1 ≤ z.2 ∧ depthEnergy A B D k z < s^2 then z.1*|z.2-k| else 0
  have hChange := affine_depth_integral f hs k
  have hScale (z : ℝ × ℝ) : f (s • z + (k,k)) = s*rescaledIntegrand A D k s z := by
    have hP : s • z + (k,k) = (r z,q z) := by
      ext <;> dsimp [r,q] <;> ring
    rw [hP]
    have hord : r z ≤ q z ↔ z.1 ≤ z.2 := by
      simp only [r,q,add_le_add_iff_left,mul_le_mul_iff_of_pos_left hs]
    by_cases hr : 0 < r z
    · have hF : depthEnergy A B D k (r z,q z) =
          s^2*(A*z.1^2*radialFactor k (r z)+D*z.2^2) := by
        unfold depthEnergy
        dsimp only
        rw [radial_excess_factor hk.ne' hr.ne' hBalance]
        unfold radialFactor
        dsimp [r,q]
        ring
      have hPred : depthEnergy A B D k (r z,q z) < s^2 ↔
          A*z.1^2*radialFactor k (r z)+D*z.2^2 < 1 := by
        rw [hF]
        constructor
        · intro hl
          by_contra! hn
          exact hl.not_ge (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (sq_nonneg s))
        · intro hl
          simpa only [mul_one] using mul_lt_mul_of_pos_left hl (sq_pos_of_pos hs)
      have hQ : |q z-k| = s*|z.2| := by
        have he : q z-k = s*z.2 := by dsimp [q]; ring
        rw [he,abs_mul,abs_of_pos hs]
      change (if 0 < r z ∧ r z ≤ q z ∧ depthEnergy A B D k (r z,q z) < s^2
        then r z * |q z-k| else 0) = s * rescaledIntegrand A D k s z
      unfold rescaledIntegrand
      change _ = s * (if 0 < r z ∧ z.1 ≤ z.2 ∧ A*z.1^2*radialFactor k (r z)+D*z.2^2 < 1
        then r z * |z.2| else 0)
      simp only [hr,true_and,hord,hPred,hQ]
      split <;> ring
    · change (if 0 < r z ∧ _ then _ else _) = _
      unfold rescaledIntegrand
      change _ = s * (if 0 < r z ∧ z.1 ≤ z.2 ∧ A*z.1^2*radialFactor k (r z)+D*z.2^2 < 1
        then r z * |z.2| else 0)
      simp [hr]
  change (∫ z, f z) / _ = _
  rw [hChange]
  simp_rw [hScale]
  rw [integral_const_mul]
  field_simp

private theorem ellipse_boundary_null {H D : ℝ} (hD : 0 < D) :
    (volume : Measure (ℝ × ℝ)) {z | H*z.1^2+D*z.2^2 = 1} = 0 := by
  change (volume.prod volume) {z | H*z.1^2+D*z.2^2 = 1} = 0
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun (by fun_prop) measurable_const)
  exact Filter.Eventually.of_forall fun u => by
    let R := Real.sqrt ((1-H*u^2)/D)
    have hSubset : Prod.mk u ⁻¹' {z : ℝ × ℝ | H*z.1^2+D*z.2^2 = 1} ⊆ {R,-R} := by
      intro v hv
      change H*u^2+D*v^2 = 1 at hv
      have hSq : v^2 = (1-H*u^2)/D := (eq_div_iff hD.ne').2 (by linarith only [hv])
      have hR : |v| = R := by simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hSq
      rcases le_or_gt 0 v with h | h
      · exact Or.inl ((abs_of_nonneg h).symm.trans hR)
      · exact Or.inr (Set.mem_singleton_iff.mpr ((eq_neg_of_add_eq_zero_left) (by rw [← hR,abs_of_neg h]; ring)))
    change (volume : Measure ℝ) _ = 0
    exact measure_mono_null hSubset (((Set.finite_singleton (-R)).insert R).measure_zero volume)

private theorem rescaled_integrand_limit {A D k : ℝ} (hA : 0 < A) (hD : 0 < D) (hk : 0 < k) :
    Tendsto (fun s => ∫ z, rescaledIntegrand A D k s z) (𝓝[>] (0:ℝ))
      (𝓝 (k * (2/(3*D*Real.sqrt (5*A))))) := by
  let F := 𝓝[>] (0:ℝ)
  let L := 1/Real.sqrt A
  let M := 1/Real.sqrt D
  let V : Set (ℝ × ℝ) := Metric.ball (0,0) (max L M)
  let f (z : ℝ × ℝ) : ℝ := if z.1 ≤ z.2 ∧ 5*A*z.1^2+D*z.2^2 < 1 then |z.2| else 0
  have hF : Tendsto (fun s : ℝ => s) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ s in F, 0 < s := self_mem_nhdsWithin
  have hSmall := hF.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  have hInt : (∫ z, k*f z) = k * (2/(3*D*Real.sqrt (5*A))) := by
    rw [integral_const_mul]
    congr 1
    exact weighted_half_ellipse_integral (by positivity) hD
  rw [← hInt]
  apply tendsto_integral_filter_of_dominated_convergence (V.indicator (fun _ => (k+L)*M))
  · exact Filter.Eventually.of_forall fun s => by
      have hMeas : Measurable (rescaledIntegrand A D k s) := by
        unfold rescaledIntegrand radialFactor
        have hLeft : Measurable fun z : ℝ × ℝ => k+s*z.1 := by fun_prop
        have hLevel : Measurable fun z : ℝ × ℝ =>
            A*z.1^2*(1+(6*k*(k+s*z.1)^2+4*k^2*(k+s*z.1)+2*k^3)/(3*(k+s*z.1)^3))+D*z.2^2 := by
          fun_prop
        apply Measurable.ite
        · exact (measurableSet_lt measurable_const hLeft).inter
            ((measurableSet_le measurable_fst measurable_snd).inter
              (measurableSet_lt hLevel measurable_const))
        · fun_prop
        · exact measurable_const
      exact hMeas.aestronglyMeasurable
  · filter_upwards [hPos,hSmall] with s hs hs₁
    exact Filter.Eventually.of_forall (rescaled_support_and_bound hA hD hk hs hs₁)
  · have h := (show IntegrableOn (fun _ : ℝ × ℝ => (k+L)*M) V volume from
      integrableOn_const measure_ball_ne_top)
    exact h.integrable_indicator Metric.isOpen_ball.measurableSet
  · have hAE : ∀ᵐ z : ℝ × ℝ ∂volume, 5*A*z.1^2+D*z.2^2 ≠ 1 := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using ellipse_boundary_null (H := 5*A) hD
    filter_upwards [hAE] with z hz
    have hR : Tendsto (fun s => k+s*z.1) F (𝓝 k) := by
      simpa only [zero_mul,add_zero] using
        (tendsto_const_nhds (x := k)).add (hF.mul_const z.1)
    have hRad : Tendsto (fun s => radialFactor k (k+s*z.1)) F (𝓝 5) :=
      (radial_shape_limit hk).comp hR
    have hP : Tendsto (fun s => A*z.1^2*radialFactor k (k+s*z.1)+D*z.2^2)
        F (𝓝 (5*A*z.1^2+D*z.2^2)) := by
      have hLim : A*z.1^2*5+D*z.2^2 = 5*A*z.1^2+D*z.2^2 := by ring
      rw [← hLim]
      exact (hRad.const_mul (A*z.1^2)).add_const (D*z.2^2)
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · by_cases hOrder : z.1 ≤ z.2
      · rw [show f z = |z.2| by simp [f,hOrder,hlt]]
        apply (hR.mul_const |z.2|).congr'
        filter_upwards [hR.eventually (Ioi_mem_nhds hk),hP.eventually (Iio_mem_nhds hlt)]
          with s hs hm
        change 0 < k+s*z.1 at hs
        change A*z.1^2*radialFactor k (k+s*z.1)+D*z.2^2 < 1 at hm
        simp [rescaledIntegrand,hs,hOrder,hm]
      · simp [f,rescaledIntegrand,hOrder]
    · rw [show f z = 0 by simp [f,not_lt_of_ge hgt.le],mul_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [hP.eventually (Ioi_mem_nhds hgt)] with s hs
      have hm : ¬ A*z.1^2*radialFactor k (k+s*z.1)+D*z.2^2 < 1 := not_lt_of_ge hs.le
      simp [rescaledIntegrand,hm]

private theorem weighted_depth_small_excess {A B D k : ℝ} (hA : 0 < A) (hD : 0 < D) (hk : 0 < k)
    (hBalance : 2*A*k^5 = 3*B) :
    Tendsto (fun ε => weightedDepthIntegral A B D k ε / (Real.sqrt ε)^3) (𝓝[>] (0:ℝ))
      (𝓝 (2*k/(3*D*Real.sqrt (5*A)))) := by
  let F := 𝓝[>] (0:ℝ)
  have hPos : ∀ᶠ ε in F, 0 < ε := self_mem_nhdsWithin
  have hSqrt : Tendsto Real.sqrt F F := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact hPos.mono fun _ h => Real.sqrt_pos.2 h
  have hL := (rescaled_integrand_limit hA hD hk).comp hSqrt
  have hC : k*(2/(3*D*Real.sqrt (5*A))) = 2*k/(3*D*Real.sqrt (5*A)) := by ring
  rw [hC] at hL
  apply hL.congr'
  filter_upwards [hPos] with ε hε
  have hId := (weightedDepth_rescale (D := D) hk (Real.sqrt_pos.2 hε) hBalance).symm
  rw [Real.sq_sqrt hε.le] at hId
  exact hId

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap ContactProfile ContactCurve

private theorem radial_mixed_identity {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hRho : rho ∈ Ioo 0 1) :
    -rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2) =
      2 * radialCoefficient rho rho 1 := by
  simp only [radialCoefficient,mul_one,sub_self,mul_zero,zero_mul,add_zero]
  change _ = 2 * (rho^7 * (6*U rho-(8-7*rho+6*rho^2)*(10*rho^3-15*rho^4)) /
    (2*U rho*U rho))
  unfold U
  unfold anchorRadialNumerator at hRoot
  field_simp [hRho.1.ne', (sub_pos.mpr hRho.2).ne']
  linear_combination 4 * hRoot

/-- The fixed-excess branch disagreement coefficient has an explicit positive
small-excess asymptote. The normalization is the cube of the square root of the excess. -/
theorem moving_cap_branch_disagreement_small_excess :
    let read (input : ℝ × ℝ × (ℝ × ℝ)) :=
      -(input.2.2.1*(input.1*(input.2.2.2-input.2.1))*
        (-76+106*input.1-72*input.1^2)/(2*(1-input.1)^2))
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let B := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*B/(2*A))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let C (z : ℝ × ℝ) := read (rho,k,z)
    let energy (z : ℝ × ℝ) := A*(z.1^2-k^2)+B/z.1^3-B/k^3+D*(z.2-k)^2
    let K (ε : ℝ) := ∫ z : ℝ × ℝ,
      if 0 < z.1 ∧ z.1 ≤ z.2 ∧ energy z < ε then 4*|C z|/G else 0
    Tendsto (fun ε => K ε / (Real.sqrt ε)^3) (𝓝[>] (0:ℝ))
      (𝓝 (16*k/(3*G*Real.sqrt (5*A)))) := by
  intro read rho hRoot A B D k G C energy K
  obtain ⟨hRho,hA,_,hD,hk,hBalance,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < A at hA
  change 0 < D at hD
  change 2*A*k^5 = 3*B at hBalance
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hId := radial_mixed_identity hRoot hRho
  change -rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2) = 2*D at hId
  have hK (ε : ℝ) : K ε = (8*D/G) * weightedDepthIntegral A B D k ε := by
    unfold K weightedDepthIntegral
    change (∫ z : ℝ × ℝ, if 0 < z.1 ∧ z.1 ≤ z.2 ∧ depthEnergy A B D k z < ε
      then 4*|C z|/G else 0) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ z.2 ∧ depthEnergy A B D k z < ε
    · simp only [ite_eq_left hz]
      have hC : C z = (2*D*z.1) * (z.2-k) := by
        calc
          C z = (-rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) * (z.1*(z.2-k)) := by
            dsimp [C,read]
            ring
          _ = _ := by rw [hId]; ring
      rw [hC,abs_mul,abs_of_pos (mul_pos (mul_pos (by norm_num) hD) hz.1)]
      ring
    · simp [hz]
  have hLimit := tendsto_const_nhds (x := 8*D/G) |>.mul
    (weighted_depth_small_excess hA hD hk hBalance)
  convert hLimit using 1
  · ext ε
    rw [hK]
    ring
  · congr 1
    field_simp [hG.ne',hD.ne', (Real.sqrt_pos.2 (by positivity : 0 < 5*A)).ne']
    ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
