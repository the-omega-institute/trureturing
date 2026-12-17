/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: An absolute mixed weight integrated over a smooth radial sublevel. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell

open Filter MeasureTheory Set Real
open scoped Topology

private theorem integral_weighted_abs_hasFDerivAt {P A : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [MeasurableSpace A] {μ : Measure A} {o : P} {U : Set P}
    {c g : P → A → ℝ} {c' g' : A → P →L[ℝ] ℝ} {C : A → ℝ}
    (hU : U ∈ 𝓝 o)
    (hm : ∀ p ∈ U, AEStronglyMeasurable (fun a => |c p a| *g p a) μ)
    (hi : Integrable (fun a => |c o a| *g o a) μ)
    (hdm : AEStronglyMeasurable (fun a =>
      (SignType.sign (c o a) : ℝ) • (g o a • c' a) + |c o a| • g' a) μ)
    (hBound : ∀ᵐ a ∂μ, ∀ p ∈ U, ‖|c p a| *g p a - |c o a| *g o a‖ ≤ C a*‖p-o‖)
    (hC : Integrable C μ)
    (hd : ∀ᵐ a ∂μ, c o a ≠ 0 ∧ HasFDerivAt (c · a) (c' a) o ∧ HasFDerivAt (g · a) (g' a) o) :
    HasFDerivAt (fun p => ∫ a, |c p a| *g p a ∂μ)
      (∫ a, (SignType.sign (c o a) : ℝ) • (g o a • c' a) + |c o a| • g' a ∂μ) o := by
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' hU hm hi hdm hBound hC ?_).2
  filter_upwards [hd] with a ⟨hne,hc,hg⟩
  convert (hc.abs hne).mul hg using 1
  module

private theorem sin_nonzero_ae_polar :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (-π) π), sin θ ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hzero : ∀ᵐ θ : ℝ, θ ≠ 0 := by simp [ae_iff,measure_singleton]
  filter_upwards [hzero] with θ hn hθ
  exact fun hz => hn ((sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hz)


private theorem polar_radius_sine_nonzero_ae {k : ℝ} (hk : k ≠ 0) :
    let θ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let u := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ∀ᵐ z ∂θ.prod (u.prod u), k*z.2.2*sin z.1 ≠ 0 := by
  intro θ u
  have hm : MeasurableSet {z : ℝ × ℝ × ℝ | k*z.2.2*sin z.1 ≠ 0} := by
    have hf : Continuous (fun z : ℝ × ℝ × ℝ => k*z.2.2*sin z.1) := by fun_prop
    exact (isOpen_ne_fun hf continuous_const).measurableSet
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  filter_upwards [sin_nonzero_ae_polar] with a ha
  have hr : ∀ᵐ r ∂u, r ≠ 0 := by
    have hzero : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff,measure_singleton]
    exact hzero.filter_mono (ae_mono (Measure.restrict_le_self (s := Icc (0:ℝ) 1)))
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · have hf : Continuous (fun z : ℝ × ℝ => k*z.2*sin a) := by fun_prop
    exact (isOpen_ne_fun hf continuous_const).measurableSet
  · exact Eventually.of_forall fun _ => hr.mono (fun r hr => mul_ne_zero (mul_ne_zero hk hr) ha)


private theorem weighted_abs_difference_bound {c c₀ g g₀ K L M N e : ℝ}
    (hc : |c-c₀| ≤ K*e) (hg : |g-g₀| ≤ L*e)
    (hG : |g| ≤ M) (hC : |c₀| ≤ N)
    (hK : 0 ≤ K*e) (hL : 0 ≤ L*e) :
    |( |c| * g) - (|c₀| * g₀)| ≤ (M*K+N*L)*e := by
  have habs : |( |c| - |c₀| )| ≤ |c-c₀| := abs_abs_sub_abs_le_abs_sub _ _
  calc
    |( |c| * g) - (|c₀| * g₀)| = |(|c|-|c₀|)*g+|c₀| *(g-g₀)| := by ring_nf
    _ ≤ |(|c|-|c₀|)*g| + |( |c₀| * (g-g₀) )| := abs_add_le _ _
    _ = |( |c| - |c₀| )| *|g|+|c₀| *|g-g₀| := by rw [abs_mul,abs_mul,abs_abs]
    _ ≤ K*e*M+N*(L*e) := add_le_add
      (mul_le_mul (habs.trans hc) hG (abs_nonneg _) hK)
      (mul_le_mul hC hg (abs_nonneg _) ((abs_nonneg _).trans hC))
    _ = _ := by ring


private theorem radial_weight_to_unit_interval (C U : ℝ → ℝ) {R J : ℝ} (hR : 0 < R) :
    (∫ r in Ico (0:ℝ) R, (4*r*|C r|)/(J*U r)) =
      ∫ u in Icc (0:ℝ) 1, |C (R*u)| * (4*R^2*u/(J*U (R*u))) := by
  let f (r : ℝ) := (4*r*|C r|)/(J*U r)
  have heq :
      (∫ r in (0:ℝ)..R, f r) =
        R * ∫ u in (0:ℝ)..1, f (R*u) := by
    simpa only [smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) f R).symm
  rw [integral_Ico_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR.le, ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ r in (0:ℝ)..R, f r) = _
  rw [heq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  unfold f
  ring


open Filter Metric MeasureTheory Set
open scoped Topology ContDiff

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smooth_compact_parameter_bounds {F : P × X → ℝ} {p₀ : P} {K : Set X}
    (hK : IsCompact K) (hF : ∀ z ∈ K, ContDiffAt ℝ 1 F (p₀,z)) :
    ∃ ε > 0, ∃ M ≥ 0, ∃ C ≥ 0, ∀ p ∈ closedBall p₀ ε, ∀ z ∈ K,
      ContDiffAt ℝ 1 F (p,z) ∧ ‖F (p,z)‖ ≤ M ∧
        ‖F (p,z)-F (p₀,z)‖ ≤ C*‖p-p₀‖ := by
  have hNear : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, ContDiffAt ℝ 1 F (p,z) :=
    hK.eventually_forall_of_forall_eventually fun z hz => (hF z hz).eventually (by simp)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let ε := r/2
  have hε : 0 < ε := half_pos hr
  have hClosed : closedBall p₀ ε ⊆ {p | ∀ z ∈ K, ContDiffAt ℝ 1 F (p,z)} :=
    (closedBall_subset_ball (half_lt_self hr)).trans hBall
  let D := closedBall p₀ ε ×ˢ K
  have hD : IsCompact D := (isCompact_closedBall p₀ ε).prod hK
  have hSmooth (x : P × X) (hx : x ∈ D) : ContDiffAt ℝ 1 F x :=
    hClosed hx.1 x.2 hx.2
  have hContinuous : ContinuousOn F D :=
    fun x hx => (hSmooth x hx).continuousAt.continuousWithinAt
  have hDerivative : ContinuousOn (fderiv ℝ F) D := fun x hx =>
    ((hSmooth x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn hContinuous
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hDerivative
  refine ⟨ε,hε,max M 0,le_max_right ..,max C 0,le_max_right ..,?_⟩
  intro p hp z hz
  refine ⟨hClosed hp z hz,(hM (p,z) ⟨hp,hz⟩).trans (le_max_left ..),?_⟩
  have hPart (u : P) (hu : u ∈ closedBall p₀ ε) :
      HasFDerivAt (fun y => F (y,z))
        ((fderiv ℝ F (u,z)).comp (ContinuousLinearMap.inl ℝ P X)) u := by
    refine ((hSmooth (u,z) ⟨hu,hz⟩).differentiableAt (by simp)).hasFDerivAt.comp u ?_
    exact (hasFDerivAt_id u).prodMk (hasFDerivAt_const z u)
  apply (convex_closedBall p₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (hPart u hu).hasFDerivWithinAt) ?_ (mem_closedBall_self hε.le) hp
  intro u hu
  calc
    ‖(fderiv ℝ F (u,z)).comp (ContinuousLinearMap.inl ℝ P X)‖
        ≤ ‖fderiv ℝ F (u,z)‖ * ‖ContinuousLinearMap.inl ℝ P X‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F (u,z)‖ * 1 :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ P X) (norm_nonneg _)
    _ ≤ max C 0 := by rw [mul_one]; exact (hC (u,z) ⟨hu,hz⟩).trans (le_max_left ..)


variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem integral_smooth_compact_weighted_abs {c g : P × X → ℝ} {p₀ : P} {K : Set X}
    (hK : IsCompact K) (hSupport : ∀ᵐ z ∂μ, z ∈ K)
    (hc : ∀ z ∈ K, ContDiffAt ℝ 1 c (p₀,z))
    (hg : ∀ z ∈ K, ContDiffAt ℝ 1 g (p₀,z))
    (hNonzero : ∀ᵐ z ∂μ, c (p₀,z) ≠ 0) :
    let c' (z : X) := (fderiv ℝ c (p₀,z)).comp (ContinuousLinearMap.inl ℝ P X)
    let g' (z : X) := (fderiv ℝ g (p₀,z)).comp (ContinuousLinearMap.inl ℝ P X)
    (∀ᶠ p in 𝓝 p₀, Integrable (fun z => |c (p,z)| * g (p,z)) μ) ∧
    HasFDerivAt (fun p => ∫ z, |c (p,z)| * g (p,z) ∂μ)
      (∫ z, (SignType.sign (c (p₀,z)) : ℝ) • (g (p₀,z) • c' z) + |c (p₀,z)| • g' z ∂μ) p₀ := by
  intro c' g'
  obtain ⟨e,he,M,hM,C,hC,hc⟩ := smooth_compact_parameter_bounds hK hc
  obtain ⟨f,hf,N,hN,D,hD,hg⟩ := smooth_compact_parameter_bounds hK hg
  let U := closedBall p₀ (min e f)
  have hEc (p : P) (hp : p ∈ U) : p ∈ closedBall p₀ e :=
    closedBall_subset_closedBall (min_le_left ..) hp
  have hEg (p : P) (hp : p ∈ U) : p ∈ closedBall p₀ f :=
    closedBall_subset_closedBall (min_le_right ..) hp
  have hp₀ : p₀ ∈ U := mem_closedBall_self (le_of_lt (lt_min he hf))
  have hcCont (p : P) (hp : p ∈ U) : ContinuousOn (fun z => c (p,z)) K := by
    intro z hz
    exact ((hc p (hEc p hp) z hz).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hgCont (p : P) (hp : p ∈ U) : ContinuousOn (fun z => g (p,z)) K := by
    intro z hz
    exact ((hg p (hEg p hp) z hz).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hRes : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hSupport
  have hcDeriv : ContinuousOn c' K := by
    intro z hz
    have h := ((hc p₀ (hEc p₀ hp₀) z hz).1.continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk continuousAt_id)
    exact (h.clm_comp continuousAt_const).continuousWithinAt
  have hgDeriv : ContinuousOn g' K := by
    intro z hz
    have h := ((hg p₀ (hEg p₀ hp₀) z hz).1.continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk continuousAt_id)
    exact (h.clm_comp continuousAt_const).continuousWithinAt
  refine ⟨?_,?_⟩
  · filter_upwards [closedBall_mem_nhds p₀ (lt_min he hf)] with p hp
    rw [← hRes]
    exact ((hcCont p hp).abs.mul (hgCont p hp)).integrableOn_compact hK
  refine integral_weighted_abs_hasFDerivAt (C := fun _ => N*C+M*D)
    (closedBall_mem_nhds p₀ (lt_min he hf)) ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · intro p hp
    rw [← hRes]
    exact ((hcCont p hp).abs.mul (hgCont p hp)).aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
  · rw [← hRes]
    exact ((hcCont p₀ hp₀).abs.mul (hgCont p₀ hp₀)).integrableOn_compact hK
  · rw [← hRes]
    have hcm := (hcCont p₀ hp₀).aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hgm := (hgCont p₀ hp₀).aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hcd := hcDeriv.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hgd := hgDeriv.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hs : Measurable (fun u : ℝ => (SignType.sign u : ℝ)) := by
      have h : (fun u : ℝ => (SignType.sign u : ℝ)) =
          fun u => if 0 < u then 1 else if u < 0 then -1 else 0 := by
        funext u
        rcases lt_trichotomy 0 u with h | rfl | h
        · simp [h]
        · simp
        · simp [h, not_lt_of_gt h]
      rw [h]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hAbs := (hcCont p₀ hp₀).abs.aestronglyMeasurable_of_isCompact
      (μ := μ) hK hK.measurableSet
    exact (((hs.comp_aemeasurable hcm.aemeasurable).aestronglyMeasurable).smul
      (hgm.smul hcd)).add (hAbs.smul hgd)
  · filter_upwards [hSupport] with z hz
    intro p hp
    have hcB := hc p (hEc p hp) z hz
    have hgB := hg p (hEg p hp) z hz
    exact weighted_abs_difference_bound hcB.2.2 hgB.2.2 hgB.2.1
      (hc p₀ (hEc p₀ hp₀) z hz).2.1 (mul_nonneg hC (norm_nonneg _)) (mul_nonneg hD (norm_nonneg _))
  · filter_upwards [hSupport,hNonzero] with z hz hn
    refine ⟨hn,?_,?_⟩
    · exact ((hc p₀ (hEc p₀ hp₀) z hz).1.differentiableAt (by simp)).hasFDerivAt.comp p₀
        ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const z p₀))
    · exact ((hg p₀ (hEg p₀ hp₀) z hz).1.differentiableAt (by simp)).hasFDerivAt.comp p₀
        ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const z p₀))


abbrev PolarPoint := ℝ × ℝ × ℝ

noncomputable def polarUnitMeasure : Measure PolarPoint :=
  ((volume : Measure ℝ).restrict (Ioo (-π) π)).prod
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod
      ((volume : Measure ℝ).restrict (Icc 0 1)))

instance : IsFiniteMeasure polarUnitMeasure := by
  let θ := (volume : Measure ℝ).restrict (Ioo (-π) π)
  let u := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  have : IsFiniteMeasure θ := ⟨by simp [θ, Real.volume_Ioo]⟩
  have : IsFiniteMeasure u := ⟨by simp [u, Real.volume_Icc]⟩
  change IsFiniteMeasure (θ.prod (u.prod u))
  infer_instance

abbrev polarUnitBox : Set PolarPoint := Icc (-π) π ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem polarUnitMeasure_ae_mem : ∀ᵐ z ∂polarUnitMeasure, z ∈ polarUnitBox := by
  let θ := (volume : Measure ℝ).restrict (Ioo (-π) π)
  let u := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  have hθ : ∀ᵐ a ∂θ, a ∈ Icc (-π) π :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => Ioo_subset_Icc_self h
  have hu : ∀ᵐ a ∂u, a ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  change ∀ᵐ z ∂θ.prod (u.prod u), z ∈ polarUnitBox
  apply (Measure.ae_prod_mem_iff_ae_ae_mem
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
  filter_upwards [hθ] with θ hθ
  have hPair : ∀ᵐ y ∂u.prod u, y ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Icc.prod measurableSet_Icc)).mpr
    filter_upwards [hu] with z hz
    exact hu.mono fun u hu => ⟨hz,hu⟩
  exact hPair.mono fun _ h => ⟨hθ,h⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

theorem fixed_interval_polar_factors_at_contact
    {F : (P × (ℝ × ℝ)) × ℝ → ℝ} {c U : (P × (ℝ × ℝ)) × ℝ → ℝ}
    {p₀ : P} {a R J : ℝ}
    (ha : 0 < a) (hR : √a < R) (hJ : J ≠ 0)
    (hF : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (√a/2) R,
      ContDiffAt ℝ 1 F ((p₀,z),r))
    (hBase : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r : ℝ,
      F ((p₀,z),r) = r^2-a)
    (hc : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 1 c ((p₀,z),r))
    (hU : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) ≠ 0) :
    let rad (x : P × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) R | F (x,r) = 0}
    let c₁ (x : P × PolarPoint) := c ((x.1,x.2.1,x.2.2.1),rad (x.1,x.2.1,x.2.2.1)*x.2.2.2)
    let g₁ (x : P × PolarPoint) :=
      let k := rad (x.1,x.2.1,x.2.2.1)
      4*k^2*x.2.2.2/(J*U ((x.1,x.2.1,x.2.2.1),k*x.2.2.2))
    ∀ z ∈ polarUnitBox, rad (p₀,z.1,z.2.1) = √a ∧
      ContDiffAt ℝ 1 c₁ (p₀,z) ∧ ContDiffAt ℝ 1 g₁ (p₀,z) := by
  intro rad c₁ g₁
  have hr₀ := sqrt_pos.mpr ha
  have hr := show √a ∈ Ioo (√a/2) R from ⟨half_lt_self hr₀,hR⟩
  have hrData (z : ℝ × ℝ) (hz : z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1) :
      rad (p₀,z) = √a ∧ ContDiffAt ℝ 1 rad (p₀,z) := by
    have hSmooth := hF z hz _ (Ioo_subset_Icc_self hr)
    have hRad := smooth_radial_derivative_of_base_quadratic
      (hSmooth.differentiableAt (by simp)) (hBase z hz)
    have hZero (r : ℝ) (hr' : r ∈ Icc (√a/2) R) : F ((p₀,z),r) = 0 ↔ r = √a := by
      rw [hBase z hz, sub_eq_zero]
      have hSq : (√a)^2 = a := sq_sqrt ha.le
      have hrNonneg : 0 ≤ r := (by positivity : 0 ≤ √a/2).trans hr'.1
      constructor
      · intro he
        have hProd : (r-√a)*(r+√a) = 0 := by nlinarith only [he,hSq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right (add_pos_of_nonneg_of_pos hrNonneg hr₀).ne')
      · rintro rfl
        exact hSq
    have h := smooth_unique_radial_root hr hSmooth (by rw [hRad]; positivity)
      (fun r hr' => (hF z hz r hr').continuousAt) hZero
    exact ⟨h.1,h.2.1⟩
  let project (x : P × PolarPoint) : P × (ℝ × ℝ) := (x.1,x.2.1,x.2.2.1)
  let atRadius (x : P × PolarPoint) : (P × (ℝ × ℝ)) × ℝ :=
    (project x,rad (project x)*x.2.2.2)
  have hAt (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      atRadius (p₀,z) = ((p₀,z.1,z.2.1),√a*z.2.2) ∧
        ContDiffAt ℝ 1 atRadius (p₀,z) ∧ ContDiffAt ℝ 1 (rad ∘ project) (p₀,z) := by
    have hProj : ContDiffAt ℝ 1 project (p₀,z) := by unfold project; fun_prop
    obtain ⟨hR₀,hR⟩ := hrData (z.1,z.2.1) ⟨hz.1,hz.2.1⟩
    have hR' := hR.comp (p₀,z) hProj
    refine ⟨by simp [atRadius,project,hR₀],?_,hR'⟩
    exact hProj.prodMk (hR'.mul (by fun_prop : ContDiffAt ℝ 1 (fun x : P × PolarPoint => x.2.2.2) (p₀,z)))
  have hRunit (z : PolarPoint) (hz : z ∈ polarUnitBox) : √a*z.2.2 ∈ Icc (0:ℝ) (√a) :=
    ⟨mul_nonneg hr₀.le hz.2.2.1,mul_le_of_le_one_right hr₀.le hz.2.2.2⟩
  intro z hz
  obtain ⟨hAt,hAtDiff,hRadDiff⟩ := hAt z hz
  have hBox : (z.1,z.2.1) ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.1⟩
  refine ⟨(hrData _ hBox).1,?_,?_⟩
  · have h := hc (z.1,z.2.1) hBox _ (hRunit z hz)
    rw [← hAt] at h
    exact h.comp (p₀,z) hAtDiff
  · obtain ⟨hU,hU₀⟩ := hU (z.1,z.2.1) hBox _ (hRunit z hz)
    rw [← hAt] at hU hU₀
    have hNum : ContDiffAt ℝ 1 (fun x : P × PolarPoint => 4*(rad ∘ project) x^2*x.2.2.2) (p₀,z) := by
      exact (contDiffAt_const.mul (hRadDiff.pow 2)).mul
        (by fun_prop : ContDiffAt ℝ 1 (fun x : P × PolarPoint => x.2.2.2) (p₀,z))
    exact hNum.div (contDiffAt_const.mul (hU.comp (p₀,z) hAtDiff)) (mul_ne_zero hJ hU₀)

theorem fixed_interval_polar_mass_hasFDerivAt
    {F : (P × (ℝ × ℝ)) × ℝ → ℝ} {c U : (P × (ℝ × ℝ)) × ℝ → ℝ}
    {p₀ : P} {a R J α : ℝ}
    (ha : 0 < a) (hR : √a < R) (hJ : J ≠ 0) (hα : α ≠ 0)
    (hF : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (√a/2) R,
      ContDiffAt ℝ 1 F ((p₀,z),r))
    (hBase : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r : ℝ,
      F ((p₀,z),r) = r^2-a)
    (hc : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 1 c ((p₀,z),r))
    (hU : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) ≠ 0)
    (hcBase : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      c ((p₀,z),r) = α*r*sin z.1) :
    let rad (x : P × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) R | F (x,r) = 0}
    let c₁ (x : P × PolarPoint) := c ((x.1,x.2.1,x.2.2.1),rad (x.1,x.2.1,x.2.2.1)*x.2.2.2)
    let g₁ (x : P × PolarPoint) :=
      let k := rad (x.1,x.2.1,x.2.2.1)
      4*k^2*x.2.2.2/(J*U ((x.1,x.2.1,x.2.2.1),k*x.2.2.2))
    let c' (z : PolarPoint) := (fderiv ℝ c₁ (p₀,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint)
    let g' (z : PolarPoint) := (fderiv ℝ g₁ (p₀,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint)
    (∀ᶠ p in 𝓝 p₀, Integrable (fun z => |c₁ (p,z)| * g₁ (p,z)) polarUnitMeasure) ∧
    HasFDerivAt (fun p => ∫ z, |c₁ (p,z)| * g₁ (p,z) ∂polarUnitMeasure)
      (∫ z, (SignType.sign (c₁ (p₀,z)) : ℝ) • (g₁ (p₀,z) • c' z) +
        |c₁ (p₀,z)| • g' z ∂polarUnitMeasure) p₀ := by
  intro rad c₁ g₁ c' g'
  have hFactors := fixed_interval_polar_factors_at_contact ha hR hJ hF hBase hc hU
  have hr₀ := sqrt_pos.mpr ha
  apply integral_smooth_compact_weighted_abs (K := polarUnitBox)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) polarUnitMeasure_ae_mem
  · exact fun z hz => (hFactors z hz).2.1
  · exact fun z hz => (hFactors z hz).2.2
  · have hd := polar_radius_sine_nonzero_ae (mul_ne_zero hα hr₀.ne')
    change ∀ᵐ z ∂polarUnitMeasure, (α*√a)*z.2.2*sin z.1 ≠ 0 at hd
    filter_upwards [polarUnitMeasure_ae_mem,hd] with z hz hd
    have hRunit : √a*z.2.2 ∈ Icc (0:ℝ) (√a) :=
      ⟨mul_nonneg hr₀.le hz.2.2.1,mul_le_of_le_one_right hr₀.le hz.2.2.2⟩
    change c ((p₀,z.1,z.2.1),rad (p₀,z.1,z.2.1)*z.2.2) ≠ 0
    have hRadius : rad (p₀,z.1,z.2.1) = √a := (hFactors z hz).1
    rw [hRadius,hcBase (z.1,z.2.1) ⟨hz.1,hz.2.1⟩ _ hRunit,← mul_assoc]
    exact hd


theorem uncut_polar_transport_to_fixed_interval {H D S b : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hS : 0 ≤ S) (E : (ℝ × ℝ) × ℝ → ℝ) (c U : ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let ρ := (volume : Measure ℝ).restrict (Icc (0:ℝ) S)
    let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2}
    let A := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ E q < b}
    let f := A.indicator (fun q => 4*|c q.1|/U q.1)
    let P (θ r : ℝ) := (r*cos θ/√H,r*sin θ/√D)
    let K (q : (ℝ × ℝ) × ℝ) :=
      q.1.1/(√H*√D)*f (P q.1.2 q.1.1,q.2)
    let G (z : PolarPoint) :=
      let r := R (z.1,z.2.1)*z.2.2
      |c (P z.1 r)| * (4*(R (z.1,z.2.1))^2*z.2.2/(√H*√D*U (P z.1 r)))
    (∀ z ∈ Ioo (-π) π ×ˢ Icc (0:ℝ) 1, 0 < R z ∧
      {r | r ∈ Icc 0 S ∧ E (P z.1 r,z.2) < b} = Ico 0 (R z)) →
    Integrable f (volume.prod ν) → Integrable K ((ρ.prod μ).prod ν) →
    Integrable G polarUnitMeasure →
    (∫ q, f q ∂volume.prod ν) = ∫ z, G z ∂polarUnitMeasure := by
  intro μ ν ρ Disk A f P K G hEnd hf hK hG
  have hSupp (p : ℝ × ℝ) (u : ℝ) (h : S^2 < H*p.1^2+D*p.2^2) : f (p,u) = 0 :=
    indicator_of_notMem (fun hm => h.not_ge hm.1) _
  have hPolar := elliptic_polar_unit_average hH hD hS f hSupp hf hK
  change (∫ q, f q ∂volume.prod ν) = ∫ z, (∫ r, K ((r,z.1),z.2) ∂ρ) ∂μ.prod ν at hPolar
  rw [hPolar]
  let G' (z : (ℝ × ℝ) × ℝ) := G (z.1.1,z.1.2,z.2)
  have he := measurePreserving_prodAssoc μ ν ν
  have hInt : Integrable G' ((μ.prod ν).prod ν) := he.integrable_comp_of_integrable hG
  have hAssoc : (∫ z, G z ∂polarUnitMeasure) = ∫ z, G' z ∂(μ.prod ν).prod ν :=
    (he.integral_comp ((MeasurableEquiv.prodAssoc) : ((ℝ × ℝ) × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)).measurableEmbedding G).symm
  rw [hAssoc,integral_prod G' hInt]
  apply integral_congr_ae
  have hz : ∀ᵐ z ∂μ.prod ν, z ∈ Ioo (-π) π ×ˢ Icc (0:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-π) π) measurableSet_Ioo] with z hz
    exact (ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc).mono fun u hu => ⟨hz,hu⟩
  filter_upwards [hz] with z hz
  obtain ⟨hPos,hSet⟩ := hEnd z hz
  let W (r : ℝ) := 4*r*|c (P z.1 r)|/(√H*√D*U (P z.1 r))
  have hI (r : ℝ) (hr : r ∈ Icc (0:ℝ) S) :
      K ((r,z.1),z.2) = (Ico 0 (R z)).indicator W r := by
    have hSq : H*(P z.1 r).1^2+D*(P z.1 r).2^2 = r^2 := ellipse_value_via_ellipse hH hD r z.1
    have hIn : P z.1 r ∈ Disk := by
      change H*(P z.1 r).1^2+D*(P z.1 r).2^2 ≤ S^2
      rw [hSq]
      exact pow_le_pow_left₀ hr.1 hr.2 _
    have hEq : (P z.1 r,z.2) ∈ A ↔ r ∈ Ico 0 (R z) := by
      rw [← hSet]
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
      simp [hIn,hz.2,hr]
    change r/(√H*√D)*A.indicator (fun q => 4*|c q.1|/U q.1) (P z.1 r,z.2) = _
    by_cases h : r ∈ Ico 0 (R z)
    · rw [indicator_of_mem (hEq.mpr h),indicator_of_mem h]
      dsimp [W]
      ring
    · rw [indicator_of_notMem (hEq.not.mpr h),indicator_of_notMem h,mul_zero]
  have hAe : ∀ᵐ r ∂ρ, r ∈ Icc (0:ℝ) S := ae_restrict_mem measurableSet_Icc
  rw [integral_congr_ae (hAe.mono hI), integral_indicator measurableSet_Ico]
  have hSub : Ico 0 (R z) ⊆ Icc 0 S := by
    rw [← hSet]
    exact fun _ h => h.1
  change (∫ r, W r ∂(ρ.restrict (Ico (0:ℝ) (R z)))) =
    ∫ a in Icc (0:ℝ) 1, G' (z,a)
  dsimp only [ρ]
  rw [Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hSub]
  exact radial_weight_to_unit_interval (fun r => c (P z.1 r)) (fun r => U (P z.1 r)) hPos


open Set Real MeasureTheory Filter Metric
open scoped ENNReal

theorem compact_elliptic_disk {H D S : ℝ} (hH : 0 < H) (hD : 0 < D) :
    IsCompact {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2} := by
  let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2}
  let B := max (|S|/√H) (|S|/√D)
  have hClosed : IsClosed Disk := isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : ℝ × ℝ) B).of_isClosed_subset hClosed
  intro q hq
  rw [mem_closedBall,dist_zero_right]
  apply D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference.disk_norm_bound hH hD (abs_nonneg S)
  change H*q.1^2+D*q.2^2 ≤ S^2 at hq
  simpa only [sq_abs] using hq

theorem uncut_chart_integrable {H D S b : ℝ} (hH : 0 < H) (hD : 0 < D) (hS : 0 ≤ S)
    (E : (ℝ × ℝ) × ℝ → ℝ) (W : ℝ × ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let ρ := (volume : Measure ℝ).restrict (Icc (0:ℝ) S)
    let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2}
    let A := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ E q < b}
    let f := A.indicator (fun q => W q.1)
    let P (θ r : ℝ) := (r*cos θ/√H,r*sin θ/√D)
    let K (q : (ℝ × ℝ) × ℝ) := q.1.1/(√H*√D)*f (P q.1.2 q.1.1,q.2)
    ContinuousOn E (Disk ×ˢ Icc (0:ℝ) 1) → ContinuousOn W Disk →
      Integrable f (volume.prod ν) ∧ Integrable K ((ρ.prod μ).prod ν) := by
  intro μ ν ρ Disk A f P K hE hW
  let X := Disk ×ˢ Icc (0:ℝ) 1
  have hDisk := compact_elliptic_disk (S := S) hH hD
  have hX : IsCompact X := hDisk.prod isCompact_Icc
  let E' := X.piecewise E (fun _ => 0)
  let W' := Disk.piecewise W (fun _ => 0)
  have hE' : Measurable E' := hE.measurable_piecewise continuousOn_const hX.measurableSet
  have hW' : Measurable W' := hW.measurable_piecewise continuousOn_const hDisk.measurableSet
  have hEq : A = X ∩ {q | E' q < b} := by
    ext q
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      have hq : q ∈ X := ⟨h₁,h₂⟩
      exact ⟨hq, by simpa [E', hq] using h₃⟩
    · rintro ⟨hq,hlt⟩
      exact ⟨hq.1,hq.2,by simpa [E',hq] using hlt⟩
  have hA : MeasurableSet A := hEq.symm ▸ hX.measurableSet.inter (hE' measurableSet_Iio)
  have hF' : f = A.indicator (fun q => W' q.1) := by
    apply indicator_congr
    intro q hq
    simp [W',show q.1 ∈ Disk from hq.1]
  have hF : Measurable f := hF'.symm ▸ (hW'.comp measurable_fst).indicator hA
  obtain ⟨C,hC⟩ := hDisk.exists_bound_of_continuousOn hW
  have hB (q : (ℝ × ℝ) × ℝ) : ‖f q‖ ≤ X.indicator (fun _ => max C 0) q := by
    by_cases hq : q ∈ A
    · rw [show f q = W q.1 from indicator_of_mem hq _,
        indicator_of_mem (show q ∈ X from ⟨hq.1,hq.2.1⟩)]
      exact (hC q.1 hq.1).trans (le_max_left ..)
    · rw [show f q = 0 from indicator_of_notMem hq _,norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_right ..) _
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hVol : (volume.prod ν) X ≠ ⊤ := by
    change (volume.prod ν) (Disk ×ˢ Icc (0:ℝ) 1) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hDisk.measure_lt_top.ne
      (measure_ne_top _ _)
  constructor
  · exact ((integrableOn_const (C := max C 0) hVol).integrable_indicator
      hX.measurableSet).mono' hF.aestronglyMeasurable (Eventually.of_forall hB)
  · have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
    have hMeas : Measurable K := by
      unfold K P
      fun_prop
    apply (integrable_const (S/(√H*√D)*max C 0)).mono' hMeas.aestronglyMeasurable
    have hr : ∀ᵐ r ∂ρ, r ∈ Icc (0:ℝ) S := ae_restrict_mem measurableSet_Icc
    have hr₁ : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Icc (0:ℝ) S :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
        (hr.mono fun _ h => .of_forall fun _ => h)
    have hr₂ : ∀ᵐ z ∂(ρ.prod μ).prod ν, z.1.1 ∈ Icc (0:ℝ) S :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst.fst measurableSet_Icc)).mpr
        (hr₁.mono fun _ h => .of_forall fun _ => h)
    filter_upwards [hr₂] with q hq
    have hC' : ‖f (P q.1.2 q.1.1,q.2)‖ ≤ max C 0 := by
      apply (hB _).trans
      by_cases hx : (P q.1.2 q.1.1,q.2) ∈ X
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact le_max_right _ _
    rw [show K q = q.1.1/(√H*√D)*f (P q.1.2 q.1.1,q.2) from rfl,
      norm_mul,Real.norm_of_nonneg (div_nonneg hq.1 (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_right hq.2 (by positivity))
      hC' (norm_nonneg _) (div_nonneg hS (by positivity))


private theorem integral_abs_sin_on_angle :
    (∫ θ in Ioo (-π) π, |sin θ|) = 4 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    ((neg_nonpos.mpr pi_pos.le).trans pi_pos.le)]
  have hNeg : ∫ θ in (-π)..0, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (-π)..0, -(sin θ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (neg_nonpos.mpr pi_pos.le)]
        intro x hx
        exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1)
      _ = 2 := by rw [intervalIntegral.integral_neg,integral_sin]; norm_num
  have hPos : ∫ θ in (0:ℝ)..π, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (0:ℝ)..π, sin θ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_pos.le]
        intro x hx
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      _ = 2 := by rw [integral_sin]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_sin.abs.intervalIntegrable (-π) 0) (continuous_sin.abs.intervalIntegrable 0 π)]
  rw [hNeg,hPos]
  norm_num

theorem integral_base_polar_density {H G k a : ℝ} :
    (∫ z, (8*k*(√a)^3/(G*√H)) * |sin z.1| * z.2.2^2 ∂polarUnitMeasure) =
      32*k*(√a)^3/(3*G*√H) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
  let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let w := 8*k*(√a)^3/(G*√H)
  have hUnit : ∫ _ : ℝ, (1:ℝ) ∂ν = 1 := by
    change ∫ _ in Icc (0:ℝ) 1, (1:ℝ) = 1
    simp [Measure.restrict_apply,measureReal_def,Real.volume_Icc]
  have hSquare : ∫ u, u^2 ∂ν = 1/3 := by
    change ∫ u : ℝ in Icc (0:ℝ) 1, u^2 = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  change (∫ z : PolarPoint, w * |sin z.1| * z.2.2^2 ∂μ.prod (ν.prod ν)) = _
  have hForm : (fun z : PolarPoint => w * |sin z.1| * z.2.2^2) =
      fun z => w * (|sin z.1| * ((1:ℝ) * z.2.2^2)) := by ext z; simp [mul_assoc]
  rw [hForm,integral_const_mul,integral_prod_mul (fun θ => |sin θ|)
    (fun z : ℝ × ℝ => 1*z.2^2), integral_prod_mul (fun _ : ℝ => (1:ℝ)) (fun u : ℝ => u^2)]
  change w * ((∫ θ in Ioo (-π) π, |sin θ|) * ((∫ _ : ℝ, (1:ℝ) ∂ν) * ∫ u, u^2 ∂ν)) = _
  rw [integral_abs_sin_on_angle,hUnit,hSquare]
  dsimp [w]
  ring

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
