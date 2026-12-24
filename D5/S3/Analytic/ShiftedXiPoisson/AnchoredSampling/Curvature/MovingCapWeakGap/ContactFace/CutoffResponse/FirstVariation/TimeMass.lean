/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMass
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Even and odd angular moments evaluate the mass derivative along a sloped level. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeDensity
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMass

noncomputable section

set_option maxHeartbeats 3000000

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeDensity
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy (stationary_contact_germ)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed (mixedMovingTimeProfile)

section

open Real MeasureTheory Set

private theorem abs_sine_reflection_moment (f : ℝ → ℝ) (hfc : Continuous f)
    (hfe : ∀ x, f (-x) = -f x) :
    (∫ x in Ioo (-π) π, |sin x| * f x) = 0 := by
  let g (x : ℝ) := |sin x| * f x
  have hgc : Continuous g := continuous_sin.abs.mul hfc
  change (∫ x in Ioo (-π) π, g x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    ((neg_nonpos.mpr pi_pos.le).trans pi_pos.le)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (-π) 0) (hgc.intervalIntegrable 0 π)]
  have hleft : (∫ x in (-π)..0, g x) = -(∫ x in (0:ℝ)..π, g x) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) g
    rw [neg_zero] at h
    rw [← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    simp [g, hfe]
  rw [hleft, neg_add_cancel]

private theorem polar_cross_hessian_moment :
    (∫ x in Ioo (-π) π, |sin x| * (cos x*sin x)) = 0 := by
  apply abs_sine_reflection_moment _ (continuous_cos.mul continuous_sin)
  intro x
  simp

private theorem timescale_linear_mixed_horizontal_moment :
    (∫ x in Ioo (-π) π, (SignType.sign (sin x) : ℝ) * cos x) = 0 := by
  let g (x : ℝ) := (SignType.sign (sin x) : ℝ) * cos x
  change (∫ x in Ioo (-π) π, g x) = _
  have hm : Measurable (fun r : ℝ => (SignType.sign r : ℝ)) := by
    have h : (fun r : ℝ => (SignType.sign r : ℝ)) =
        fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
      funext r
      rcases lt_trichotomy 0 r with h | rfl | h
      · simp [h]
      · simp
      · simp [h, not_lt_of_gt h]
    rw [h]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hi : ∀ (a b : ℝ), IntervalIntegrable g volume a b := by
    intro a b
    have hgs : StronglyMeasurable g :=
      ((hm.comp continuous_sin.measurable).mul continuous_cos.measurable).stronglyMeasurable
    have hbd (x : ℝ) : ‖g x‖ ≤ 1 := by
      have hs : ‖(SignType.sign (sin x) : ℝ)‖ ≤ 1 := by
        rcases lt_trichotomy 0 (sin x) with h | h | h
        · simp [h]
        · simp [← h]
        · simp [h]
      unfold g
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (by simpa [Real.norm_eq_abs] using abs_cos_le_one x)
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    exact Integrable.of_bound hgs.aestronglyMeasurable 1 (.of_forall hbd)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    ((neg_nonpos.mpr pi_pos.le).trans pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π)]
  have hleft : (∫ x in (-π)..0, g x) = -(∫ x in (0:ℝ)..π, g x) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) g
    rw [neg_zero] at h
    rw [← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have hs : ((SignType.sign (-sin x) : SignType) : ℝ) = -(SignType.sign (sin x) : ℝ) := by
      rcases lt_trichotomy 0 (sin x) with hx | hx | hx
      · rw [sign_pos hx, sign_neg (neg_lt_zero.mpr hx)]
        norm_num
      · simp [← hx]
      · rw [sign_neg hx, sign_pos (neg_pos.mpr hx)]
        norm_num
    change g (-x) = -g x
    rw [show g (-x) = (SignType.sign (-sin x) : ℝ) * cos x by simp [g], hs]
    unfold g
    ring
  rw [hleft, neg_add_cancel]

end

section

open Set Filter Real MeasureTheory
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass (polar_odd_mixed_moment)


private theorem real_sign_measurable : Measurable (fun r : ℝ => (SignType.sign r : ℝ)) := by
  have h : (fun r : ℝ => (SignType.sign r : ℝ)) =
      fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
    funext r
    rcases lt_trichotomy 0 r with h | rfl | h
    · simp [h]
    · simp
    · simp [h, not_lt_of_gt h]
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem real_sign_norm_le_one (r : ℝ) : ‖(SignType.sign r : ℝ)‖ ≤ 1 := by
  rcases lt_trichotomy 0 r with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

private theorem real_sign_of_pos_mul {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (SignType.sign (c*s) : ℝ) = (SignType.sign s : ℝ) := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · simp [hs,mul_pos hc hs]
  · simp
  · simp [hs,mul_neg_of_pos_of_neg hc hs]

private theorem real_sign_mul_self_eq_abs (s : ℝ) : (SignType.sign s : ℝ)*s = |s| := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · simp [hs, abs_of_pos hs]
  · simp
  · simp [hs, abs_of_neg hs]

private theorem time_cutoff_weighted_moments {H G k a K P Q L N : ℝ} :
    (∫ z : PolarPoint,
      K*((8*k*(√a)^3/(G*√H))* |sin z.1| *z.2.2^2) +
        P*(|sin z.1| *(cos z.1*sin z.1))*z.2.2^2 +
        Q*(|sin z.1| *(cos z.1)^3)*z.2.2^2 +
        L*(|sin z.1| *cos z.1)*z.2.2^3 +
        N*((SignType.sign (sin z.1) : ℝ)*cos z.1)*z.2.2^2 ∂polarUnitMeasure) =
      K*(32*k*(√a)^3/(3*G*√H)) := by
  let f (z : PolarPoint) := K*((8*k*(√a)^3/(G*√H))* |sin z.1| *z.2.2^2)
  let p (z : PolarPoint) := P*(|sin z.1| *(cos z.1*sin z.1))*z.2.2^2
  let q (z : PolarPoint) := Q*(|sin z.1| *(cos z.1)^3)*z.2.2^2
  let l (z : PolarPoint) := L*(|sin z.1| *cos z.1)*z.2.2^3
  let n (z : PolarPoint) := N*((SignType.sign (sin z.1) : ℝ)*cos z.1)*z.2.2^2
  have hBox : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hI {g : PolarPoint → ℝ} (hg : Continuous g) : Integrable g polarUnitMeasure := by
    obtain ⟨C,hC⟩ := hBox.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C (polarUnitMeasure_ae_mem.mono fun z hz => hC z hz)
  have hf : Integrable f polarUnitMeasure := hI (by unfold f; fun_prop)
  have hp : Integrable p polarUnitMeasure := hI (by unfold p; fun_prop)
  have hq : Integrable q polarUnitMeasure := hI (by unfold q; fun_prop)
  have hl : Integrable l polarUnitMeasure := hI (by unfold l; fun_prop)
  have hn : Integrable n polarUnitMeasure := by
    have hm : Measurable n := by
      have hs : Measurable (fun z : PolarPoint => (SignType.sign (sin z.1) : ℝ)) :=
        real_sign_measurable.comp (continuous_sin.measurable.comp measurable_fst)
      unfold n
      fun_prop (disch := assumption)
    refine Integrable.of_bound hm.aestronglyMeasurable ‖N‖ ?_
    filter_upwards [polarUnitMeasure_ae_mem] with z hz
    have hR : ‖z.2.2‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hz.2.2.1] using hz.2.2.2
    have hθ : ‖cos z.1‖ ≤ 1 := by simpa [Real.norm_eq_abs] using abs_cos_le_one z.1
    have hs : ‖(SignType.sign (sin z.1) : ℝ)‖ ≤ 1 := real_sign_norm_le_one _
    have hh₁ := mul_le_mul hs hθ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    have hh₂ : ‖z.2.2‖^2 ≤ 1 := by nlinarith [mul_nonneg (norm_nonneg z.2.2) (sub_nonneg.mpr hR)]
    unfold n
    rw [norm_mul,norm_mul,norm_mul,norm_pow]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hh₁ hh₂ (by positivity) (by positivity : 0 ≤ (1:ℝ)*1)) (norm_nonneg N)]
  have hP : (∫ z, p z ∂polarUnitMeasure) = 0 := by
    unfold p
    simp_rw [mul_assoc P]
    rw [integral_const_mul]
    unfold polarUnitMeasure
    rw [integral_prod_mul (fun θ => |sin θ| *(cos θ*sin θ)) (fun z : ℝ × ℝ => z.2^2),
      polar_cross_hessian_moment,zero_mul,mul_zero]
  have hQ : (∫ z, q z ∂polarUnitMeasure) = 0 := by
    convert polar_odd_mixed_moment (fun u => u^2) 0 Q using 2
    funext z
    dsimp [q]
    ring
  have hL : (∫ z, l z ∂polarUnitMeasure) = 0 := by
    convert polar_odd_mixed_moment (fun u => u^3) L 0 using 2
    funext z
    dsimp [l]
    ring
  have hN : (∫ z, n z ∂polarUnitMeasure) = 0 := by
    unfold n
    simp_rw [mul_assoc N]
    rw [integral_const_mul]
    unfold polarUnitMeasure
    rw [integral_prod_mul (fun θ => (SignType.sign (sin θ) : ℝ)*cos θ) (fun z : ℝ × ℝ => z.2^2),
      timescale_linear_mixed_horizontal_moment,zero_mul,mul_zero]
  change (∫ z, (f+ p+q+l+n) z ∂polarUnitMeasure) = _
  rw [show (∫ z, (f+p+q+l+n) z ∂polarUnitMeasure) =
      (∫ z, f z ∂polarUnitMeasure) + (∫ z, p z ∂polarUnitMeasure) +
      (∫ z, q z ∂polarUnitMeasure) + (∫ z, l z ∂polarUnitMeasure) +
      (∫ z, n z ∂polarUnitMeasure) from
    calc
      _ = (∫ z, (f+p+q+l) z ∂polarUnitMeasure) + (∫ z, n z ∂polarUnitMeasure) :=
        integral_add (((hf.add hp).add hq).add hl) hn
      _ = _ := by
        rw [show (∫ z, (f+p+q+l) z ∂polarUnitMeasure) = (∫ z, (f+p+q) z ∂polarUnitMeasure) +
            (∫ z, l z ∂polarUnitMeasure) from integral_add ((hf.add hp).add hq) hl,
          show (∫ z, (f+p+q) z ∂polarUnitMeasure) = (∫ z, (f+p) z ∂polarUnitMeasure) +
            (∫ z, q z ∂polarUnitMeasure) from integral_add (hf.add hp) hq,
          show (∫ z, (f+p) z ∂polarUnitMeasure) = (∫ z, f z ∂polarUnitMeasure) +
            (∫ z, p z ∂polarUnitMeasure) from integral_add hf hp],
    hP,hQ,hL,hN,add_zero,add_zero,add_zero,add_zero]
  unfold f
  rw [integral_const_mul, integral_base_polar_density]

end

section

open Real


private theorem cutoff_time_density_decomposition
    {H D G k a u θ b m W C : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    (hk : 0 < k) (ha : 0 < a) (hu : 0 < u) :
    let r := √a
    let B := 8*k*r^3/(G*√H)
    let J := √H*√D
    let q (v : ℝ) : ℝ × ℝ := (v*cos θ/√H,v*sin θ/√D)
    let E (v : ℝ × ℝ) := 7*k*H*v.1^2+m*v.1*v.2+7*k*D*v.2^2+W*(4/3)*H*v.1^3/k
    let r' := (b-E (q r))/(2*r)
    let q₀ := q (r*u)
    let q' := q (r'*u)
    let c₀ := 2*D*k*q₀.2
    let c' := C*q₀.1+12*D*k^2*q₀.2-W*(2*D*q₀.1*q₀.2)+2*D*k*q'.2
    let K := k+3*(b-7*k*a)/(2*a)
    let P := -(B*(3/(2*a))*m*r^2/(√H*√D))
    let Q := -(B*(3/(2*a))*W*(4/3)*H*(r/√H)^3/k)
    let L := -(W*2*D*r^2/(√H*√D)*4*r^2/(J*G))
    let N := C*(r/√H)*4*r^2/(J*G)
    (SignType.sign c₀ : ℝ)*c'*(4*r^2*u/(J*G)) +
      |c₀| * ((8*r*r'*u-20*k*r^2*u)/(J*G)) =
      K*(B* |sin θ| *u^2) + P*(|sin θ| *(cos θ*sin θ))*u^2 +
        Q*(|sin θ| *(cos θ)^3)*u^2 + L*(|sin θ| *cos θ)*u^3 +
        N*((SignType.sign (sin θ) : ℝ)*cos θ)*u^2 := by
  intro r B J q E r' q₀ q' c₀ c' K P Q L N
  have hr : 0 < r := sqrt_pos.mpr ha
  have hsH := sqrt_pos.mpr hH
  have hsD := sqrt_pos.mpr hD
  have hrSq : r^2=a := sq_sqrt ha.le
  have hq₀ : q₀ = ((r/√H)*u*cos θ,(r/√D)*u*sin θ) := by
    unfold q₀ q
    congr 1 <;> ring
  have hq' : q' = ((r'/√H)*u*cos θ,(r'/√D)*u*sin θ) := by
    unfold q' q
    congr 1 <;> ring
  let M := 2*D*k*(r/√D)*u
  have hM : 0 < M := by unfold M; positivity
  have hc₀ : c₀ = M*sin θ := by
    rw [show c₀ = 2*D*k*q₀.2 from rfl,hq₀]
    dsimp [M]
    ring
  have hsign : (SignType.sign c₀ : ℝ) = (SignType.sign (sin θ) : ℝ) := by
    rw [hc₀]
    exact real_sign_of_pos_mul hM _
  have habs : |c₀| = M* |sin θ| := by rw [hc₀,abs_mul,abs_of_pos hM]
  have hEd : E (q r) = 7*k*a + m*r^2/(√H*√D)*(cos θ*sin θ) +
      W*(4/3)*H*(r/√H)^3/k*(cos θ)^3 := by
    unfold E q
    dsimp only
    have hc : cos θ^2+sin θ^2=1 := cos_sq_add_sin_sq θ
    rw [← hrSq, ← sq_sqrt hH.le, ← sq_sqrt hD.le]
    simp only [sqrt_sq (sqrt_nonneg H),sqrt_sq (sqrt_nonneg D)]
    field_simp [hsH.ne',hsD.ne']
    linear_combination (21*k^2*(√H)*(√D))*hc
  have hB : B = 4*r^2/(J*G)*(2*D*k*r/√D) := by
    unfold B J
    field_simp [hG.ne',hsH.ne',hsD.ne']
    rw [sq_sqrt hD.le]
    ring
  have htr : r'/r = (b-E (q r))/(2*a) := by
    unfold r'
    rw [← hrSq]
    field_simp [hr.ne']
  have hlinear : r' = r*((b-E (q r))/(2*a)) := (div_eq_iff hr.ne').mp htr |>.trans (mul_comm _ _)
  rw [hsign,habs,show c' = C*q₀.1+12*D*k^2*q₀.2-W*(2*D*q₀.1*q₀.2)+2*D*k*q'.2 from rfl,hq₀,hq']
  rw [hlinear,hEd]
  unfold K P Q L N M
  rw [hB]
  linear_combination
    (12*D*k^2*(r/√D)*u - W*(2*D*(r/√H)*u*cos θ*(r/√D)*u) +
      2*D*k*(r*((b-(7*k*a+m*r^2/(√H*√D)*(cos θ*sin θ)+W*(4/3)*H*(r/√H)^3/k*(cos θ)^3))/(2*a))/√D)*u)
      *(4*r^2*u/(J*G))*real_sign_mul_self_eq_abs (sin θ)

end

section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactBranchVariableGeometry MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass (weighted_polar_derivative_of_path)

theorem actual_time_mass_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let G := jointSeparation rho (0,k,k)
    HasDerivAt (fun t => actualPolarMass rho S W x ((t,k),a+b'*t))
      ((k+3*(b'-7*k*a)/(2*a))*(32*k*(√a)^3/(3*G*√H))) 0 := by
  intro H D a hS G
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  let p₀ : LevelParameter := ((0,k),a)
  let chart := polarChart (H := H) (D := D) W x
  let c := mixedAverage rho ∘ chart
  let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
  let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
  let F (u : PolarArguments) := energyAverage rho (chart u) -
    (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
  let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
  let c₁ (u : LevelParameter × PolarPoint) := c ((u.1,u.2.1,u.2.2.1),rad (u.1,u.2.1,u.2.2.1)*u.2.2.2)
  let g₁ (u : LevelParameter × PolarPoint) :=
    let r := rad (u.1,u.2.1,u.2.2.1)
    4*r^2*u.2.2.2/(√H*√D*U ((u.1,u.2.1,u.2.2.1),r*u.2.2.2))
  have hx₁ : ContDiffAt ℝ 1 x (0,k) := hx.of_le (by norm_num)
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hContact := actual_polar_contact_data hRoot hk hW₀ hW hx₀ hx₁
  have hChart (z : ℝ × ℝ) (r : ℝ) :
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) := (hContact z r).1
  have hC (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 c ((p₀,z),r) := (hContact z r).2.1
  have hU (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) = G :=
    ⟨(hContact z r).2.2.1,(hContact z r).2.2.2.1⟩
  have hFSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 F ((p₀,z),r) :=
    (hContact z r).2.2.2.2.1
  have hBase (z : ℝ × ℝ) (r : ℝ) : F ((p₀,z),r) = r^2-a :=
    (hContact z r).2.2.2.2.2
  have hFactors := fixed_interval_polar_factors_at_contact (J := √H*√D) ha hS
    (mul_ne_zero (sqrt_ne_zero'.mpr hH) (sqrt_ne_zero'.mpr hD))
    (fun z _ r _ => hFSmooth z r) (fun z _ r => hBase z r)
    (fun z _ r _ => hC z r)
    (fun z _ r _ => ⟨(hU z r).1,(hU z r).2.trans_ne hG.ne'⟩)
  let b (t : ℝ) := a+b'*t
  let path (t : ℝ) : LevelParameter := ((t,k),b t)
  let v : LevelParameter := ((1,0),b')
  have ho : path 0 = p₀ := by simp [path,b,p₀]
  have hPath : HasDerivAt path v 0 :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)).prodMk (by
      simpa [b] using (((hasDerivAt_id (0:ℝ)).const_mul b').const_add a))
  let A := anchorScaleCoefficient rho 1
  let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
  let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
  let m := 2*k*α-3*γ/k^4
  let speed := -(k^2*α+γ/k^3)/(2*D)
  let C := -deriv (fun r => mixedMovingTimeProfile rho k speed r k) k
  let r := √a
  let J := √H*√D
  let B := 8*k*r^3/(G*√H)
  let K := k+3*(b'-7*k*a)/(2*a)
  let P := -(B*(3/(2*a))*m*r^2/(√H*√D))
  let Q := -(B*(3/(2*a))*deriv W 0*(4/3)*H*(r/√H)^3/k)
  let L := -(deriv W 0*2*D*r^2/(√H*√D)*4*r^2/(J*G))
  let N := C*(r/√H)*4*r^2/(J*G)
  let pder (z : PolarPoint) :=
    K*(B* |sin z.1| *z.2.2^2) + P*(|sin z.1| *(cos z.1*sin z.1))*z.2.2^2 +
      Q*(|sin z.1| *(cos z.1)^3)*z.2.2^2 + L*(|sin z.1| *cos z.1)*z.2.2^3 +
      N*((SignType.sign (sin z.1) : ℝ)*cos z.1)*z.2.2^2
  have hK : ∀ᵐ z ∂polarUnitMeasure, z.2.2*sin z.1 ≠ 0 := by
    simpa [polarUnitMeasure] using (polar_radius_sine_nonzero_ae (k := 1) one_ne_zero)
  have hNonzero : ∀ᵐ z ∂polarUnitMeasure, c₁ (p₀,z) ≠ 0 := by
    filter_upwards [hK,polarUnitMeasure_ae_mem] with z hz hBox
    change c ((p₀,z.1,z.2.1),rad (p₀,z.1,z.2.1)*z.2.2) ≠ 0
    have hRadius : rad (p₀,z.1,z.2.1) = √a := (hFactors z hBox).1
    rw [hRadius]
    change mixedAverage rho (chart ((p₀,z.1,z.2.1),√a*z.2.2)) ≠ 0
    rw [hChart,mixed_average_at_contact hRoot hk]
    change (2*D)*k*(√a*z.2.2*sin z.1/√D) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by positivity) hk₀.ne')
      (div_ne_zero (by simpa [mul_assoc] using mul_ne_zero (sqrt_ne_zero'.mpr ha) hz)
        (sqrt_ne_zero'.mpr hD))
  have hPoint : ∀ᵐ z ∂polarUnitMeasure, HasDerivAt
      (fun t => |c₁ (path t,z)| * g₁ (path t,z)) (pder z) 0 := by
    filter_upwards [hK,polarUnitMeasure_ae_mem] with z hNZ hz
    have hu : 0 < z.2.2 := lt_of_le_of_ne hz.2.2.1 (left_ne_zero_of_mul hNZ).symm
    have hJet := actual_cutoff_density_time_jet (b' := b') hRoot hk hW₀ hW hx₀ hx.continuousAt hStat
      (z.1,z.2.1) (u := z.2.2) (Or.inr (right_ne_zero_of_mul hNZ)) hS
    have hVal := cutoff_time_density_decomposition (θ := z.1) (b := b') (m := m)
      (W := deriv W 0) (C := C) hH hD hG hk₀ ha hu
    change HasDerivAt (fun t => |c₁ (path t,z)| * g₁ (path t,z)) _ 0 at hJet
    convert hJet using 1
    exact hVal.symm
  have hMass := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx₁ hS).2.2.2.2
  have hResult := weighted_polar_derivative_of_path ho hPath
    (fun z hz => (hFactors z hz).2.1) (fun z hz => (hFactors z hz).2.2) hPoint hNonzero hMass
  change HasDerivAt (fun t => actualPolarMass rho S W x (path t))
    (∫ z, pder z ∂polarUnitMeasure) 0 at hResult
  have hInt := time_cutoff_weighted_moments (H := H) (G := G) (k := k) (a := a)
    (K := K) (P := P) (Q := Q) (L := L) (N := N)
  change (∫ z, pder z ∂polarUnitMeasure) = _ at hInt
  rwa [hInt] at hResult

end

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMass
