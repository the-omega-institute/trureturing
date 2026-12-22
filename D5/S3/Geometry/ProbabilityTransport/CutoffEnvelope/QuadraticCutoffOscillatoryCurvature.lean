/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffOscillatoryCurvature
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffOscillatoryCurvature
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Show that quadratic primitive rates and a cubic envelope remainder can coexist with oscillatory curvature. -/

import Mathlib.Analysis.Calculus.LHopital
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem weightedCos_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ 3 * Real.cos y⁻¹)
      (3 * x ^ 2 * Real.cos x⁻¹ + x * Real.sin x⁻¹) x := by
  have h := ((hasDerivAt_id x).pow 3).mul (hasDerivAt_inv hx).cos
  change HasDerivAt (fun y : ℝ => y ^ 3 * Real.cos y⁻¹) _ x at h
  convert h using 1
  all_goals norm_num [id]
  all_goals field_simp [hx]

private theorem weightedOscillation_tendsto_zero (trig : ℝ → ℝ) (bound : ∀ x, |trig x| ≤ 1)
    {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun t : ℝ => t ^ k * trig t⁻¹) (𝓝 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => |t| ^ k) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |t| ^ k) := continuous_abs.pow k
    simpa [zero_pow hk] using hc.tendsto 0
  apply squeeze_zero_norm (fun t => ?_) hpow
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  simpa using (mul_le_mul_of_nonneg_left (bound t⁻¹) (pow_nonneg (abs_nonneg t) k))

private theorem continuous_weightedOscillation (trig : ℝ → ℝ) (htrig : Continuous trig)
    (bound : ∀ x, |trig x| ≤ 1) {k : ℕ} (hk : k ≠ 0) :
    Continuous (fun t : ℝ => t ^ k * trig t⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    simpa [ContinuousAt, zero_pow hk] using weightedOscillation_tendsto_zero trig bound hk
  · exact (continuousAt_id.pow k).mul (htrig.continuousAt.comp (continuousAt_inv₀ ht))

private theorem weightedSine_integral_bound {t : ℝ} (ht : 0 < t) :
    |∫ x in (0 : ℝ)..t, x * Real.sin x⁻¹| ≤ 4 * t ^ 3 := by
  have hc : Continuous (fun x : ℝ => x ^ 2 * Real.cos x⁻¹) :=
    continuous_weightedOscillation Real.cos Real.continuous_cos Real.abs_cos_le_one (by decide)
  have hs : Continuous (fun x : ℝ => x * Real.sin x⁻¹) := by
    simpa only [pow_one] using
      continuous_weightedOscillation Real.sin Real.continuous_sin Real.abs_sin_le_one
        (k := 1) (by decide)
  have h3c : Continuous (fun x : ℝ => 3 * (x ^ 2 * Real.cos x⁻¹)) :=
    continuous_const.mul hc
  have hInt : IntervalIntegrable (fun x : ℝ => 3 * (x ^ 2 * Real.cos x⁻¹) + x * Real.sin x⁻¹)
      volume 0 t := (h3c.add hs).intervalIntegrable 0 t
  have rateAtZero : Tendsto (fun x : ℝ => x ^ 3 * Real.cos x⁻¹) (𝓝[>] 0) (𝓝 0) :=
    (weightedOscillation_tendsto_zero Real.cos Real.abs_cos_le_one
      (k := 3) (by decide)).mono_left nhdsWithin_le_nhds
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (f := fun x : ℝ => x ^ 3 * Real.cos x⁻¹)
    (fun x hx => (mul_assoc (3 : ℝ) (x ^ 2) _).symm ▸
      weightedCos_hasDerivAt (ne_of_gt hx.1)) hInt rateAtZero
    ((weightedCos_hasDerivAt ht.ne').continuousAt.continuousWithinAt)
  rw [intervalIntegral.integral_add (h3c.intervalIntegrable 0 t) (hs.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, sub_zero] at identity
  have hCosInt : |∫ x in (0 : ℝ)..t, x ^ 2 * Real.cos x⁻¹| ≤ t ^ 3 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := t ^ 2) (f := fun x : ℝ => x ^ 2 * Real.cos x⁻¹) (by
        intro x hx
        rw [uIoc_of_le ht.le] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
        exact (mul_le_of_le_one_right (sq_nonneg x) (Real.abs_cos_le_one _)).trans
          (pow_le_pow_left₀ hx.1.le hx.2 2))
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ht, pow_succ] using h
  have hCosPoint : |t ^ 3 * Real.cos t⁻¹| ≤ t ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_pos ht]
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (Real.abs_cos_le_one _)
  have hMulCosInt : |3 * (∫ x in (0 : ℝ)..t, x ^ 2 * Real.cos x⁻¹)| ≤ 3 * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  calc
    _ = |t ^ 3 * Real.cos t⁻¹ - 3 * (∫ x in (0 : ℝ)..t, x ^ 2 * Real.cos x⁻¹)| := by
      congr 1
      linarith
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

private theorem weightedSine_scaled_integral :
    Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, x * Real.sin x⁻¹) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  apply squeeze_zero_norm' _ hb
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ (sq_pos_of_pos ht)]
  convert weightedSine_integral_bound ht using 1
  ring

private theorem oscillatoryDensity_primitive :
    Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, x * (1 + Real.sin x⁻¹ / 2)) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hs : Continuous (fun x : ℝ => x * Real.sin x⁻¹) := by
    simpa only [pow_one] using
      continuous_weightedOscillation Real.sin Real.continuous_sin Real.abs_sin_le_one
        (k := 1) (by decide)
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    (weightedSine_scaled_integral.div_const 2)
  rw [zero_div, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have intEq : (∫ x in (0 : ℝ)..t, x * (1 + Real.sin x⁻¹ / 2)) =
      (∫ x in (0 : ℝ)..t, x) + (∫ x in (0 : ℝ)..t, x * Real.sin x⁻¹) / 2 := by
    have hd : Continuous (fun x : ℝ => (x * Real.sin x⁻¹) / 2) := hs.div_const 2
    rw [← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add (f := fun x : ℝ => x) (continuous_id.intervalIntegrable 0 t)
        (hd.intervalIntegrable 0 t)]
    congr 1
    funext x
    ring
  rw [intEq, integral_id]
  field_simp [ht.ne']
  ring

private noncomputable def oscillatoryProfile (t : ℝ) : ℝ := t * (1 + Real.sin t⁻¹ / 2)

private noncomputable def oscillatoryCapDensity (x : ℝ) : ℝ := oscillatoryProfile (min |x + 1| |x|)

private theorem continuous_oscillatoryProfile : Continuous oscillatoryProfile := by
  have hs : Continuous (fun x : ℝ => x * Real.sin x⁻¹) := by
    simpa only [pow_one] using
      continuous_weightedOscillation Real.sin Real.continuous_sin Real.abs_sin_le_one
        (k := 1) (by decide)
  unfold oscillatoryProfile
  convert (continuous_id.add (hs.div_const 2)) using 1
  funext x
  change x * (1 + Real.sin x⁻¹ / 2) = x + x * Real.sin x⁻¹ / 2
  ring

private theorem continuous_oscillatoryCapDensity : Continuous oscillatoryCapDensity := by
  exact continuous_oscillatoryProfile.comp ((continuous_id.add continuous_const).abs.min continuous_abs)

private theorem oscillatoryProfile_pos {t : ℝ} (ht : 0 < t) : 0 < oscillatoryProfile t := by
  unfold oscillatoryProfile
  have hs := Real.neg_one_le_sin t⁻¹
  exact mul_pos ht (by linarith)

private theorem oscillatoryCapDensity_nonneg (x : ℝ) : 0 ≤ oscillatoryCapDensity x := by
  unfold oscillatoryCapDensity
  have hd : 0 ≤ min |x + 1| |x| := le_min (abs_nonneg _) (abs_nonneg _)
  rcases hd.eq_or_lt with h | h
  · simp [← h, oscillatoryProfile]
  · exact (oscillatoryProfile_pos h).le

private theorem oscillatoryCapDensity_left {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    oscillatoryCapDensity (-1 + t) = oscillatoryProfile t := by
  unfold oscillatoryCapDensity
  rw [show -1 + t + 1 = t by ring, abs_of_nonneg h0,
    abs_of_nonpos (by linarith : -1 + t ≤ 0), min_eq_left (by linarith)]

private theorem oscillatoryCapDensity_right {t : ℝ} (h : 0 ≤ t) :
    oscillatoryCapDensity t = oscillatoryProfile t := by
  unfold oscillatoryCapDensity
  rw [abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg h, min_eq_right (by linarith)]

private theorem oscillatoryCapDensity_equal_mass {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (∫ x in (-1 : ℝ)..(-1 + t), oscillatoryCapDensity x) = ∫ x in 0..t, oscillatoryCapDensity x := by
  rw [show -1 + t = t - 1 by ring, show (-1 : ℝ) = 0 - 1 by ring,
    ← intervalIntegral.integral_comp_sub_right (f := oscillatoryCapDensity)
      (a := 0) (b := t)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  change oscillatoryCapDensity (x - 1) = oscillatoryCapDensity x
  rw [show x - 1 = -1 + x by ring, oscillatoryCapDensity_left hx.1 (hx.2.trans ht.2),
    oscillatoryCapDensity_right hx.1]

private theorem oscillatoryCapDensity_curvature {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    let C := densityCap continuous_oscillatoryCapDensity
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    HasDerivAt (deriv H) (B / 2 + oscillatoryProfile t / 2) (1 - 2 * t) := by
  let C := densityCap continuous_oscillatoryCapDensity
  let B := (C : Measure ℝ).real (Ioc 0 1)
  have hn := oscillatoryCapDensity_nonneg
  have hR : t < 1 := by linarith [ht.2]
  have hOrder : -1 + t < t := by linarith
  have hLeft : -1 < -1 + t := by linarith [ht.1]
  have hfR : 0 < oscillatoryCapDensity t := by
    rw [oscillatoryCapDensity_right ht.1.le]
    exact oscillatoryProfile_pos ht.1
  have hcenter : (-1 + t) + t = -(1 - 2 * t) := by ring
  have hMass : (C : Measure ℝ).real (Ico (-1) (-1 + t) ∪ Ioc t 1) = B := by
    rw [(tail_readouts continuous_oscillatoryCapDensity (fun x _ => hn x) hLeft.le hOrder.le hR.le).1]
    change _ = (C : Measure ℝ).real (Ioc 0 1)
    have hOrig := (tail_readouts continuous_oscillatoryCapDensity (fun x _ => hn x)
      (L := -1) (R := 0) le_rfl (by norm_num) (by norm_num)).1
    rw [Ico_self, empty_union, intervalIntegral.integral_same, zero_add] at hOrig
    rw [hOrig, oscillatoryCapDensity_equal_mass ⟨ht.1.le, ht.2.le⟩]
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_oscillatoryCapDensity.intervalIntegrable 0 t)
      (continuous_oscillatoryCapDensity.intervalIntegrable t 1)
  obtain ⟨_, _, _, _, _, _, _, hd⟩ :=
    interiorCurvatureNonneg continuous_oscillatoryCapDensity hn hLeft hOrder hR hfR hcenter hMass
  convert hd using 1
  rw [oscillatoryCapDensity_left ht.1.le ht.2.le, oscillatoryCapDensity_right ht.1.le]
  field_simp [(oscillatoryProfile_pos ht.1).ne']
  ring

private noncomputable def oscillatoryBudget : ℝ :=
  ∫ x in (0 : ℝ)..1, oscillatoryCapDensity x

private theorem oscillatoryBudget_cap_mass :
    (densityCap continuous_oscillatoryCapDensity : Measure ℝ).real (Ioc (0 : ℝ) 1) = oscillatoryBudget := by
  have h := (tail_readouts continuous_oscillatoryCapDensity (fun x _ => oscillatoryCapDensity_nonneg x)
    (L := -1) (R := 0) le_rfl (by norm_num) (by norm_num)).1
  simpa [oscillatoryBudget] using h

private noncomputable def normalizedOscillatoryCurvature (eps : ℝ) : ℝ :=
  let C := densityCap continuous_oscillatoryCapDensity
  let B := oscillatoryBudget
  let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
  (deriv (deriv H) (1 - eps) - B / 2) / eps

private theorem normalizedOscillatoryCurvature_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    normalizedOscillatoryCurvature (2 * t) = (1 + Real.sin t⁻¹ / 2) / 4 := by
  have hd := (oscillatoryCapDensity_curvature ht).deriv
  change deriv (deriv (envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2)
    (densityCap continuous_oscillatoryCapDensity) ((densityCap continuous_oscillatoryCapDensity : Measure ℝ).real (Ioc 0 1))))
    (1 - 2 * t) = (densityCap continuous_oscillatoryCapDensity : Measure ℝ).real (Ioc 0 1) / 2 + oscillatoryProfile t / 2 at hd
  rw [oscillatoryBudget_cap_mass] at hd
  dsimp only [normalizedOscillatoryCurvature]
  rw [hd, add_sub_cancel_left]
  unfold oscillatoryProfile
  field_simp [ht.1.ne']
  ring

private noncomputable def phaseDisplacement (phase : ℝ) (n : ℕ) : ℝ :=
  (phase + (n : ℝ) * (2 * Real.pi))⁻¹

private theorem phaseDisplacement_tendsto {phase : ℝ} (hp : 0 < phase) :
    Tendsto (phaseDisplacement phase) atTop (𝓝[>] 0) := by
  have hMul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hPhase : Tendsto (fun n : ℕ => phase + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hp.le) hMul
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp hPhase, Eventually.of_forall fun n => mem_Ioi.mpr ?_⟩
  exact inv_pos.mpr (by positivity)

private theorem phaseSlope_tendsto {phase : ℝ} (hp : 0 < phase) :
    Tendsto (fun n => 2 * phaseDisplacement phase n) atTop (𝓝[>] 0) := by
  have h := tendsto_nhdsWithin_iff.mp (phaseDisplacement_tendsto hp)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [mul_zero] using h.1.const_mul 2, ?_⟩
  filter_upwards [h.2] with n hn
  exact mem_Ioi.mpr (mul_pos (by norm_num) (mem_Ioi.mp hn))

private theorem normalizedOscillatoryCurvature_along_phase {phase : ℝ} (hp : 0 < phase) :
    Tendsto (fun n => normalizedOscillatoryCurvature (2 * phaseDisplacement phase n))
      atTop (𝓝 ((1 + Real.sin phase / 2) / 4)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(phaseDisplacement_tendsto hp) (Ioo_mem_nhdsGT (by norm_num : 0 < (1 / 2 : ℝ)))]
    with n hn
  rw [normalizedOscillatoryCurvature_eq hn, phaseDisplacement, inv_inv,
    Real.sin_add_nat_mul_two_pi]

private theorem oscillatoryEnvelope_no_scaled_curvature_limit : ¬ ∃ L : ℝ, Tendsto normalizedOscillatoryCurvature (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hPos : 0 < Real.pi / 2 := by positivity
  have hNeg : 0 < Real.pi / 2 + Real.pi := by positivity
  have ha := tendsto_nhds_unique (hL.comp (phaseSlope_tendsto hPos))
    (normalizedOscillatoryCurvature_along_phase hPos)
  have hb := tendsto_nhds_unique (hL.comp (phaseSlope_tendsto hNeg))
    (normalizedOscillatoryCurvature_along_phase hNeg)
  rw [Real.sin_pi_div_two] at ha
  rw [Real.sin_add_pi, Real.sin_pi_div_two] at hb
  linarith

private noncomputable def oscillatoryMoment : ℝ :=
  ∫ x in (0 : ℝ)..1, x * oscillatoryCapDensity x

private noncomputable def oscillatoryEnvelope : ℝ → ℝ :=
  envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) (densityCap continuous_oscillatoryCapDensity) oscillatoryBudget

private noncomputable def oscillatoryQuadratic (b : ℝ) : ℝ :=
  oscillatoryEnvelope 1 + oscillatoryMoment * (b - 1) + oscillatoryBudget / 4 * (b ^ 2 - 1)

private theorem oscillatoryQuadratic_derivative (b : ℝ) :
    HasDerivAt oscillatoryQuadratic (oscillatoryMoment + oscillatoryBudget * b / 2) b := by
  have h := hasDerivAt_id b
  convert (((h.sub_const 1).const_mul oscillatoryMoment).const_add (oscillatoryEnvelope 1)).add
    (((h.pow 2).sub_const 1).const_mul (oscillatoryBudget / 4)) using 1
  · rfl
  · norm_num [id]
    ring

private theorem oscillatoryEnvelope_fixed_derivative {b : ℝ} (hb : b ∈ Ico 1 2) :
    HasDerivAt oscillatoryEnvelope (oscillatoryMoment + oscillatoryBudget * b / 2) b := by
  have hs : -b ≤ (-1 : ℝ) := by linarith [hb.1]
  have hb' : b ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hb.1], hb.2⟩
  have hm : (∫ x in (-1 : ℝ)..max (-1) (-b), oscillatoryCapDensity x) +
      (∫ x in (0 : ℝ)..1, oscillatoryCapDensity x) = oscillatoryBudget := by
    simp [max_eq_left hs, oscillatoryBudget]
  have h := derivativeAtClippedTails continuous_oscillatoryCapDensity
    (fun x _ => oscillatoryCapDensity_nonneg x) (R := 0) (L := -b)
    (by norm_num) (by linarith) hb' (by ring) hm
  simpa [max_eq_left hs, oscillatoryEnvelope, oscillatoryMoment] using h

private theorem oscillatoryCapDensity_left_moment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (∫ x in (-1 : ℝ)..(-1 + t), x * oscillatoryCapDensity x) =
      (∫ x in (0 : ℝ)..t, x * oscillatoryCapDensity x) - (∫ x in (0 : ℝ)..t, oscillatoryCapDensity x) := by
  have hMoment : Continuous (fun x : ℝ => x * oscillatoryCapDensity x) :=
    continuous_id.mul continuous_oscillatoryCapDensity
  rw [show -1 + t = t - 1 by ring, show (-1 : ℝ) = 0 - 1 by ring,
    ← intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x * oscillatoryCapDensity x)
      (a := 0) (b := t),
    ← intervalIntegral.integral_sub (hMoment.intervalIntegrable 0 t)
      (continuous_oscillatoryCapDensity.intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  change (x - 1) * oscillatoryCapDensity (x - 1) = x * oscillatoryCapDensity x - oscillatoryCapDensity x
  rw [show x - 1 = -1 + x by ring, oscillatoryCapDensity_left hx.1 (hx.2.trans ht.2),
    oscillatoryCapDensity_right hx.1]
  ring

private theorem oscillatoryEnvelope_two_tails_derivative {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt oscillatoryEnvelope
      (oscillatoryMoment - (∫ x in (0 : ℝ)..t, oscillatoryCapDensity x) + oscillatoryBudget * (1 - 2 * t) / 2)
      (1 - 2 * t) := by
  have hR : t < 1 := by linarith [ht.2]
  have hOrder : -1 + t < t := by linarith
  have hx : 1 - 2 * t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hMass : (∫ x in (-1 : ℝ)..max (-1) (-1 + t), oscillatoryCapDensity x) +
      (∫ x in t..(1 : ℝ), oscillatoryCapDensity x) = oscillatoryBudget := by
    rw [max_eq_right (by linarith [ht.1]), oscillatoryCapDensity_equal_mass ⟨ht.1.le, ht.2.le⟩]
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_oscillatoryCapDensity.intervalIntegrable 0 t)
      (continuous_oscillatoryCapDensity.intervalIntegrable t 1)
  have h := derivativeAtClippedTails continuous_oscillatoryCapDensity (fun x _ => oscillatoryCapDensity_nonneg x)
    (L := -1 + t) (R := t) ⟨by linarith [ht.1], hR⟩ hOrder hx (by ring) hMass
  have hMoment : Continuous (fun x : ℝ => x * oscillatoryCapDensity x) :=
    continuous_id.mul continuous_oscillatoryCapDensity
  have hMom := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hMoment.intervalIntegrable 0 t) (hMoment.intervalIntegrable t 1)
  rw [max_eq_right (by linarith [ht.1]), oscillatoryCapDensity_left_moment ⟨ht.1.le, ht.2.le⟩] at h
  convert h using 1
  · rfl
  · unfold oscillatoryMoment
    linarith

private theorem oscillatory_right_mass_rate :
    Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..(t / 2), oscillatoryCapDensity x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 8)) := by
  have hHalf : Tendsto (fun t : ℝ => t / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    have hz : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_div] using hz.div_const 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mem_Ioi.mpr (div_pos ht (by norm_num))
  have h := (oscillatoryDensity_primitive.comp hHalf).div_const 4
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have heq : (∫ x in (0 : ℝ)..(t / 2), oscillatoryCapDensity x) =
      ∫ x in (0 : ℝ)..(t / 2), oscillatoryProfile x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by positivity : 0 ≤ t / 2)] at hx
    exact oscillatoryCapDensity_right hx.1
  change ((∫ x in (0 : ℝ)..(t / 2), oscillatoryProfile x) / (t / 2) ^ 2) / 4 = _
  rw [heq]
  field_simp [ht.ne']
  ring

private theorem oscillatoryEnvelope_cubic_remainder :
    Tendsto (fun t : ℝ => (oscillatoryEnvelope (1 - t) - oscillatoryQuadratic (1 - t)) / t ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 24)) := by
  let g := fun t : ℝ => oscillatoryEnvelope (1 - t) - oscillatoryQuadratic (1 - t)
  let dg := fun t : ℝ => ∫ x in (0 : ℝ)..(t / 2), oscillatoryCapDensity x
  have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt g (dg t) t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have h := oscillatoryEnvelope_two_tails_derivative (t := t / 2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show 1 - 2 * (t / 2) = 1 - t by ring] at h
    have hi := (hasDerivAt_id t).const_sub 1
    convert (h.comp t hi).sub ((oscillatoryQuadratic_derivative (1 - t)).comp t hi) using 1
    · rfl
    · dsimp [dg]
      ring
  have hG0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hb := (oscillatoryEnvelope_fixed_derivative (b := 1) (by norm_num)).continuousAt
    have hq := (oscillatoryQuadratic_derivative 1).continuousAt
    have hi : ContinuousAt (fun t : ℝ => 1 - t) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hb' : ContinuousAt oscillatoryEnvelope ((fun t : ℝ => 1 - t) 0) := by simpa using hb
    have hq' : ContinuousAt oscillatoryQuadratic ((fun t : ℝ => 1 - t) 0) := by simpa using hq
    have hc : ContinuousAt g 0 := (hb'.comp hi).sub (hq'.comp hi)
    have hz : g 0 = 0 := by simp [g, oscillatoryQuadratic]
    simpa only [hz] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t :=
    Eventually.of_forall fun t => by
      have h := (hasDerivAt_id t).pow 3
      change HasDerivAt (fun x : ℝ => x ^ 3) _ t at h
      simpa using h
  have hdne : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3 * t ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht.ne')
  have hy : Tendsto (fun t : ℝ => t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using h.pow 3
  change Tendsto (fun t : ℝ => g t / t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 24))
  apply HasDerivAt.lhopital_zero_nhdsGT hg hd hdne hG0 hy
  convert oscillatory_right_mass_rate.div_const 3 using 1
  · ext t
    dsimp [dg]
    rw [div_div, mul_comm]
  · norm_num

private theorem oscillatoryCapDensity_primitive_right :
    Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, oscillatoryCapDensity x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  apply oscillatoryDensity_primitive.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.le] at hx
  exact (oscillatoryCapDensity_right hx.1).symm

private theorem oscillatoryCapDensity_primitive_left :
    Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), oscillatoryCapDensity x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  apply oscillatoryCapDensity_primitive_right.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [oscillatoryCapDensity_equal_mass ⟨ht.1.le, ht.2.le⟩]

private theorem oscillatoryEnvelope_differentiable_near_cutoff :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv oscillatoryEnvelope) (1 - t) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have h := (oscillatoryCapDensity_curvature (t := t / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt
  change DifferentiableAt ℝ
    (deriv (envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2)
      (densityCap continuous_oscillatoryCapDensity)
      ((densityCap continuous_oscillatoryCapDensity : Measure ℝ).real (Ioc 0 1))))
    (1 - 2 * (t / 2)) at h
  rw [oscillatoryBudget_cap_mass, show (2 : ℝ) * (t / 2) = t by ring] at h
  exact h

private theorem oscillatoryEnvelope_eq_quadratic {b : ℝ} (hb : b ∈ Ico (1 : ℝ) 2) :
    oscillatoryEnvelope b = oscillatoryQuadratic b := by
  let G := fun x => oscillatoryEnvelope x - oscillatoryQuadratic x
  have hD (x : ℝ) (hx : x ∈ Icc 1 b) : HasDerivAt G 0 x := by
    have h := (oscillatoryEnvelope_fixed_derivative ⟨hx.1, hx.2.trans_lt hb.2⟩).sub
      (oscillatoryQuadratic_derivative x)
    change HasDerivAt G _ x at h
    simpa only [sub_self] using h
  have hc : ContinuousOn G (Icc 1 b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc
    (fun x hx => (hD x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hb.1, le_rfl⟩
  simpa [G, oscillatoryQuadratic, sub_eq_zero] using hconst

/-- A continuous nonnegative cap has matching quadratic primitive rates and a cubic excess
above the fixed-tail quadratic. The scaled second derivative still has two distinct limits
along explicit sequences on the two-tail side. -/
theorem quadratic_cutoff_primitive_rates_allow_oscillatory_curvature :
    let d := fun x : ℝ => min |x + 1| |x|
    let f := fun x : ℝ => d x * (1 + Real.sin (d x)⁻¹ / 2)
    ∃ hf : Continuous f, (∀ x, 0 ≤ f x) ∧
      let C := densityCap hf
      let B := ∫ x in (0 : ℝ)..1, f x
      let M := ∫ x in (0 : ℝ)..1, x * f x
      let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
      let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
      let curvature := fun t : ℝ => (deriv (deriv H) (1 - t) - B / 2) / t
      (C : Measure ℝ).real (Ioc (0 : ℝ) 1) = B ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
      Tendsto (fun t : ℝ => (H (1 - t) - Q (1 - t)) / t ^ 3)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 24)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) (1 - t)) ∧
      (∀ upper : Bool,
        let phase := Real.pi / 2 + (if upper then 0 else Real.pi)
        Tendsto (fun n : ℕ => curvature (2 * (phase + (n : ℝ) * (2 * Real.pi))⁻¹))
          atTop (𝓝 (if upper then 3 / 8 else 1 / 8))) ∧
      ¬ ∃ L : ℝ, Tendsto curvature (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine ⟨continuous_oscillatoryCapDensity, oscillatoryCapDensity_nonneg, oscillatoryBudget_cap_mass,
    oscillatoryCapDensity_primitive_left, oscillatoryCapDensity_primitive_right, fun b hb => oscillatoryEnvelope_eq_quadratic hb,
    oscillatoryEnvelope_cubic_remainder, oscillatoryEnvelope_differentiable_near_cutoff, ?_, ?_⟩
  · intro upper
    cases upper
    · change Tendsto (fun n : ℕ => normalizedOscillatoryCurvature
        (2 * (Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi))⁻¹)) atTop (𝓝 (1 / 8))
      have h := normalizedOscillatoryCurvature_along_phase
        (phase := Real.pi / 2 + Real.pi) (by positivity)
      norm_num [phaseDisplacement, Real.sin_add_pi, Real.sin_pi_div_two] at h
      exact h
    · change Tendsto (fun n : ℕ => normalizedOscillatoryCurvature
        (2 * (Real.pi / 2 + 0 + (n : ℝ) * (2 * Real.pi))⁻¹)) atTop (𝓝 (3 / 8))
      have h := normalizedOscillatoryCurvature_along_phase
        (phase := Real.pi / 2) (by positivity)
      norm_num [phaseDisplacement, Real.sin_pi_div_two] at h ⊢
      exact h
  · exact oscillatoryEnvelope_no_scaled_curvature_limit

end CostTransport.CutoffEnvelope
