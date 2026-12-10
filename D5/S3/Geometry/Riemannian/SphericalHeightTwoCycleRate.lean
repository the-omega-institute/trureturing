/- GID: D5/S3/Geometry/Riemannian/SphericalHeightTwoCycleRate
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightTwoCycleRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Signed radial convergence rates at the spherical height two-cycle. -/

import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial and chord convergence rates at the spherical height two-cycle. -/

open Filter Real Set
open scoped Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate

open SphericalHeightBasin SphericalHeightRetraction

noncomputable section

private def scaledCosine (η : ℝ) : ℝ := (1 + √(1 + 2 * η ^ 2)) / 2

private def multiplier (η : ℝ) : ℝ := scaledCosine η / (scaledCosine η - 1) ^ 2 - 1

private def zeroMultiplierStep : ℝ := √(4 + 2 * √5)

private def goldenRatio : ℝ := (1 + √5) / 2

private def quadraticCoefficient : ℝ := √goldenRatio * (1 + 1 / (2 * goldenRatio ^ 2))

private theorem scaledCosine_gt_two {η : ℝ} (hη : 2 < η) : 2 < scaledCosine η := by
  have hsq : (3 : ℝ) ^ 2 < 1 + 2 * η ^ 2 := by nlinarith
  have h := Real.sqrt_lt_sqrt (by norm_num) hsq
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (3 : ℝ))] at h
  unfold scaledCosine
  linarith

private theorem step_sq (η : ℝ) : η ^ 2 = 2 * scaledCosine η * (scaledCosine η - 1) := by
  unfold scaledCosine
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 2 * η ^ 2 by positivity)]

private theorem criticalRadius_trig {η : ℝ} (hη : 2 < η) :
    0 < criticalRadius η ∧ criticalRadius η < π / 2 ∧
    η * cos (criticalRadius η) = scaledCosine η ∧
    1 + (η * sin (criticalRadius η)) ^ 2 = (scaledCosine η - 1) ^ 2 := by
  let s := scaledCosine η
  have hs : 2 < s := scaledCosine_gt_two hη
  have hηpos : 0 < η := by linarith
  have hsη : s < η := by
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + η by linarith)
    nlinarith [step_sq η]
  have hq : criticalRadius η = arccos (s / η) := by
    unfold criticalRadius criticalHeight
    congr 1
    dsimp [s, scaledCosine]
    ring
  have hratio : 0 < s / η := by positivity
  have hratio' : s / η < 1 := (div_lt_one hηpos).2 hsη
  have hc : η * cos (criticalRadius η) = s := by
    rw [hq, cos_arccos (by linarith) hratio'.le, mul_div_cancel₀ _ hηpos.ne']
  refine ⟨hq ▸ arccos_pos.mpr hratio', hq ▸ arccos_lt_pi_div_two.mpr hratio, hc, ?_⟩
  have htrig := congrArg (fun z : ℝ => η ^ 2 * z) (sin_sq_add_cos_sq (criticalRadius η))
  have hcos := congrArg (fun z : ℝ => z ^ 2) hc
  nlinarith [step_sq η]

private theorem turning_at_critical {η : ℝ} (hη : 2 < η) :
    turning η (criticalRadius η) = 2 * criticalRadius η := by
  let q := criticalRadius η
  let s := scaledCosine η
  obtain ⟨hq, hq', hcos, hsin⟩ := criticalRadius_trig hη
  have hs : 2 < s := scaledCosine_gt_two hη
  have hηpos : 0 < η := by linarith
  have hs₁ : 0 < s - 1 := by linarith
  have hcosA : cos (turning η q) = 1 / (s - 1) := by
    rw [turning, cos_arctan, hsin, Real.sqrt_sq hs₁.le]
  have hcosq : cos (2 * q) = 1 / (s - 1) := by
    have hc : cos q = s / η := (eq_div_iff hηpos.ne').2 (by simpa [mul_comm] using hcos)
    rw [cos_two_mul, hc]
    field_simp [hηpos.ne', hs₁.ne']
    linear_combination -s * step_sq η
  apply strictAntiOn_cos.injOn
  · exact ⟨arctan_nonneg.mpr (mul_nonneg hηpos.le
      (sin_nonneg_of_nonneg_of_le_pi hq.le (by linarith [pi_pos]))),
      (arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])⟩
  · change 2 * q ∈ Icc 0 π
    exact ⟨by linarith, by linarith⟩
  · exact hcosA.trans hcosq.symm

private theorem eventually_radialStep_eq {η : ℝ} (hη : 2 < η) :
    radialStep η =ᶠ[𝓝 (criticalRadius η)] fun r => turning η r - r := by
  have hcont : Continuous (fun r => turning η r - r) :=
    (continuous_arctan.comp (continuous_const.mul continuous_sin)).sub continuous_id
  have hpos : 0 < turning η (criticalRadius η) - criticalRadius η := by
    rw [turning_at_critical hη]
    linarith [(criticalRadius_trig hη).1]
  filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds hpos)] with r hr
  change 0 < turning η r - r at hr
  exact (abs_of_neg (by linarith : r - turning η r < 0)).trans (neg_sub _ _)

private theorem hasDerivAt_turning (η r : ℝ) :
    HasDerivAt (turning η) (η * cos r / (1 + (η * sin r) ^ 2)) r := by
  change HasDerivAt (fun x => arctan (η * sin x)) _ r
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using ((hasDerivAt_sin r).const_mul η).arctan

private theorem hasDerivAt_radialStep {η : ℝ} (hη : 2 < η) :
    HasDerivAt (radialStep η) (multiplier η) (criticalRadius η) := by
  obtain ⟨_, _, hc, hs⟩ := criticalRadius_trig hη
  have h := (hasDerivAt_turning η (criticalRadius η)).sub (hasDerivAt_id _)
  rw [hc, hs] at h
  exact h.congr_of_eventuallyEq (eventually_radialStep_eq hη)

private theorem multiplier_bounds {η : ℝ} (hη : 2 < η) :
    -1 < multiplier η ∧ multiplier η < 1 := by
  let s := scaledCosine η
  have hs : 2 < s := scaledCosine_gt_two hη
  have hden : 0 < (s - 1) ^ 2 := pow_pos (by linarith) _
  have hl : 0 < s / (s - 1) ^ 2 := div_pos (by linarith) hden
  have hu : s / (s - 1) ^ 2 < 2 := (div_lt_iff₀ hden).2 (by
    nlinarith [mul_pos (show 0 < s - 2 by linarith) (show 0 < 2 * s - 1 by linarith)])
  change -1 < s / (s - 1) ^ 2 - 1 ∧ s / (s - 1) ^ 2 - 1 < 1
  constructor <;> linarith

private theorem multiplier_strictAnti : StrictAntiOn multiplier (Ioi 2) := by
  intro a ha b hb hab
  let s := scaledCosine a
  let t := scaledCosine b
  have hs : 2 < s := scaledCosine_gt_two ha
  have ht : 2 < t := scaledCosine_gt_two hb
  have hst : s < t := by
    have hsq : 1 + 2 * a ^ 2 < 1 + 2 * b ^ 2 := by
      have ha' : 2 < a := ha
      have hb' : 2 < b := hb
      nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < a + b by linarith)]
    have h := Real.sqrt_lt_sqrt (by positivity) hsq
    dsimp [s, t, scaledCosine]
    linarith
  change t / (t - 1) ^ 2 - 1 < s / (s - 1) ^ 2 - 1
  apply sub_lt_sub_right
  rw [div_lt_div_iff₀ (pow_pos (by linarith : 0 < t - 1) _)
    (pow_pos (by linarith : 0 < s - 1) _)]
  have hprod : 0 < s * t - 1 := by
    nlinarith [mul_pos (show 0 < s - 1 by linarith) (show 0 < t - 1 by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hst) hprod]

private theorem goldenRatio_data : 1 < goldenRatio ∧ goldenRatio ^ 2 = goldenRatio + 1 := by
  have hs : (1 : ℝ) < √5 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
  unfold goldenRatio
  exact ⟨by linarith, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩

private theorem zeroMultiplierStep_gt_two : 2 < zeroMultiplierStep := by
  have hs : (2 : ℝ) ^ 2 < 4 + 2 * √5 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  simpa [zeroMultiplierStep, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
    Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 2) hs

private theorem scaledCosine_at_zeroMultiplierStep :
    scaledCosine zeroMultiplierStep = goldenRatio ^ 2 := by
  have hηsq : zeroMultiplierStep ^ 2 = 4 + 2 * √5 := Real.sq_sqrt (by positivity)
  have hrad : 1 + 2 * zeroMultiplierStep ^ 2 = (2 + √5) ^ 2 := by
    rw [hηsq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [scaledCosine, hrad, Real.sqrt_sq (by positivity), goldenRatio_data.2]
  unfold goldenRatio
  ring

private theorem multiplier_zero : multiplier zeroMultiplierStep = 0 := by
  have hφ := goldenRatio_data
  unfold multiplier
  rw [scaledCosine_at_zeroMultiplierStep, show goldenRatio ^ 2 - 1 = goldenRatio by linarith [hφ.2]]
  rw [div_self (pow_ne_zero _ (by linarith [hφ.1])), sub_self]

private theorem multiplier_eq_zero_iff {η : ℝ} (hη : 2 < η) :
    multiplier η = 0 ↔ η = zeroMultiplierStep := by
  rw [← multiplier_zero, multiplier_strictAnti.injOn.eq_iff hη zeroMultiplierStep_gt_two]

private theorem hasDerivAt_deriv_turning (η r : ℝ) :
    HasDerivAt (deriv (turning η))
      (-(η * sin r) * (1 + (η * sin r) ^ 2 + 2 * (η * cos r) ^ 2) /
        (1 + (η * sin r) ^ 2) ^ 2) r := by
  have hEq : deriv (turning η) = (fun z => η * cos z / (1 + (η * sin z) ^ 2)) :=
    funext fun z => (hasDerivAt_turning η z).deriv
  rw [hEq]
  have hn := (hasDerivAt_cos r).const_mul η
  have hd := (((hasDerivAt_sin r).const_mul η).pow 2).const_add 1
  have h := hn.div hd (by positivity : 1 + (η * sin r) ^ 2 ≠ 0)
  convert h using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

private theorem quadratic_data :
    let η := zeroMultiplierStep
    let q := criticalRadius η
    iteratedDeriv 2 (fun r => turning η r - r) q = -2 * quadraticCoefficient := by
  dsimp only
  let η := zeroMultiplierStep
  let q := criticalRadius η
  let φ := goldenRatio
  have hφ : 1 < φ := goldenRatio_data.1
  have hφsq : φ ^ 2 = φ + 1 := goldenRatio_data.2
  have hη : 2 < η := zeroMultiplierStep_gt_two
  obtain ⟨hq, hq', hc, hd⟩ := criticalRadius_trig hη
  rw [scaledCosine_at_zeroMultiplierStep] at hc hd
  change η * cos q = φ ^ 2 at hc
  change 1 + (η * sin q) ^ 2 = (φ ^ 2 - 1) ^ 2 at hd
  rw [show φ ^ 2 - 1 = φ by linarith] at hd
  have hsin : η * sin q = √φ := by
    have hpos : 0 < η * sin q :=
      mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi hq (by linarith [pi_pos]))
    rw [← Real.sqrt_sq hpos.le]
    congr 1
    linarith
  have hfirst : deriv (fun r => turning η r - r) = fun r => deriv (turning η) r - 1 := by
    funext r
    have h := (hasDerivAt_turning η r).sub (hasDerivAt_id r)
    exact h.deriv.trans (by rw [(hasDerivAt_turning η r).deriv])
  change iteratedDeriv 2 (fun r => turning η r - r) q = _
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst,
    ((hasDerivAt_deriv_turning η q).sub_const 1).deriv, hd, hc, hsin]
  change -(√φ) * (φ ^ 2 + 2 * (φ ^ 2) ^ 2) / (φ ^ 2) ^ 2 =
    -2 * (√φ * (1 + 1 / (2 * φ ^ 2)))
  field_simp [show φ ≠ 0 by linarith]
  ring

private theorem radialStep_critical {η : ℝ} (hη : 2 < η) :
    radialStep η (criticalRadius η) = criticalRadius η := by
  rw [(eventually_radialStep_eq hη).eq_of_nhds, turning_at_critical hη]
  ring

private theorem tendsto_signed_ratio {η : ℝ} (hη : 2 < η) :
    Tendsto (fun r => (radialStep η r - criticalRadius η) / (r - criticalRadius η))
      (𝓝[≠] (criticalRadius η)) (𝓝 (multiplier η)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_radialStep hη)
  change Tendsto (fun r => slope (radialStep η) (criticalRadius η) r)
    (𝓝[≠] (criticalRadius η)) (𝓝 (multiplier η)) at h
  simpa only [slope_def_field, radialStep_critical hη] using h

/-- At the unique zero of the multiplier, the first nonzero radial term is quadratic. -/
private theorem tendsto_quadratic_ratio :
    let η := zeroMultiplierStep
    let q := criticalRadius η
    0 < quadraticCoefficient ∧
      Tendsto (fun r => (radialStep η r - q) / (r - q) ^ 2)
        (𝓝[≠] q) (𝓝 (-quadraticCoefficient)) := by
  dsimp only
  have hφ : 0 < goldenRatio := by linarith [goldenRatio_data.1]
  refine ⟨by unfold quadraticCoefficient; positivity, ?_⟩
  let η := zeroMultiplierStep
  let q := criticalRadius η
  let f := fun r => turning η r - r
  have hη : 2 < η := zeroMultiplierStep_gt_two
  have h₀ : f q = q := by
    dsimp [f, q]
    rw [turning_at_critical hη]
    ring
  have h₁ : deriv f q = 0 := by
    have h := (hasDerivAt_turning η q).sub (hasDerivAt_id q)
    obtain ⟨_, _, hc, hd⟩ := criticalRadius_trig hη
    rw [show η * cos q = scaledCosine η from hc,
      show 1 + (η * sin q) ^ 2 = (scaledCosine η - 1) ^ 2 from hd] at h
    exact h.deriv.trans multiplier_zero
  have h₂ : iteratedDeriv 2 f q = -2 * quadraticCoefficient := quadratic_data
  have hf : ContDiff ℝ 2 f := by
    exact (contDiff_arctan.comp (contDiff_const.mul contDiff_sin)).sub contDiff_id
  have ht := Real.taylor_tendsto (x₀ := q) convex_univ (mem_univ q) hf.contDiffOn
  rw [nhdsWithin_univ] at ht
  have hp (r : ℝ) : taylorWithinEval f 2 univ q r =
      q - quadraticCoefficient * (r - q) ^ 2 := by
    rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, iteratedDerivWithin_univ, iteratedDerivWithin_univ]
    rw [iteratedDeriv_one, h₀, h₁, h₂]
    norm_num [smul_eq_mul]
    ring
  have hlim := (ht.mono_left (nhdsWithin_le_nhds (s := {q}ᶜ))).sub
    (tendsto_const_nhds (x := quadraticCoefficient))
  apply (show Tendsto _ (𝓝[≠] q) (𝓝 (-quadraticCoefficient)) from by simpa only [zero_sub] using hlim).congr'
  filter_upwards [(eventually_radialStep_eq hη).filter_mono
    (nhdsWithin_le_nhds (s := {q}ᶜ)), self_mem_nhdsWithin] with r hr hne
  change (f r - taylorWithinEval f 2 univ q r) / (r - q) ^ 2 - quadraticCoefficient =
    (radialStep η r - q) / (r - q) ^ 2
  rw [hp, hr]
  change (f r - (q - quadraticCoefficient * (r - q) ^ 2)) / (r - q) ^ 2 -
    quadraticCoefficient = (f r - q) / (r - q) ^ 2
  have hrq : r - q ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hrq]
  ring

/-- Two one-step ratios compose with the earlier ratio raised to the one-step order. -/
private theorem tendsto_two_step_ratio {e : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (hne : ∀ n, e n ≠ 0)
    (h : Tendsto (fun n => e (n + 1) / e n ^ d) atTop (𝓝 c)) :
    Tendsto (fun n => e (n + 2) / e n ^ (d * d)) atTop (𝓝 (c * c ^ d)) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).mul (h.pow d)).congr fun n => ?_
  change e (n + 2) / e (n + 1) ^ d * (e (n + 1) / e n ^ d) ^ d = _
  rw [div_pow, ← pow_mul, div_mul_div_comm, mul_comm (e (n + 1) ^ d),
    mul_div_mul_right _ _ (pow_ne_zero _ (hne (n + 1)))]

private theorem tendsto_parity_index (j : ℕ) :
    Tendsto (fun n : ℕ => 2 * n + j) atTop atTop :=
  (tendsto_add_atTop_nat j).comp
    (show StrictMono (fun n : ℕ => 2 * n) by
      intro a b hab
      change 2 * a < 2 * b
      omega).tendsto_atTop

private theorem tendsto_radial_parity_rates {e : ℕ → ℝ} {η : ℝ} (j : ℕ)
    (hne : ∀ n, e n ≠ 0)
    (hm : Tendsto (fun n => e (n + 1) / e n) atTop (𝓝 (multiplier η)))
    (hK : η = zeroMultiplierStep →
      Tendsto (fun n => e (n + 1) / e n ^ 2) atTop (𝓝 (-quadraticCoefficient))) :
    (η ≠ zeroMultiplierStep →
      Tendsto (fun n => |e (2 * n + j + 2)| / |e (2 * n + j)|) atTop
        (𝓝 (multiplier η ^ 2))) ∧
    (η = zeroMultiplierStep →
      Tendsto (fun n => |e (2 * n + j + 2)| / |e (2 * n + j)| ^ 4) atTop
        (𝓝 (quadraticCoefficient ^ 3))) := by
  have hordinary : Tendsto (fun n => e (n + 2) / e n) atTop (𝓝 (multiplier η ^ 2)) := by
    simpa [pow_one, pow_two] using
      (tendsto_two_step_ratio (d := 1) hne (by simpa only [pow_one] using hm))
  refine ⟨fun _ => ?_, fun hη => ?_⟩
  · simpa only [Function.comp_def, abs_div, abs_of_nonneg (sq_nonneg (multiplier η))] using
      (continuous_abs.continuousAt.tendsto.comp hordinary).comp (tendsto_parity_index j)
  · have hquartic :
        Tendsto (fun n => e (n + 2) / e n ^ 4) atTop (𝓝 (-(quadraticCoefficient ^ 3))) := by
      convert tendsto_two_step_ratio hne (hK hη) using 2
      ring
    have hpos := tendsto_quadratic_ratio.1
    simpa only [Function.comp_def, abs_div, abs_pow, abs_neg, abs_of_pos (pow_pos hpos 3)] using
      (continuous_abs.continuousAt.tendsto.comp hquartic).comp (tendsto_parity_index j)

section Orbit

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chord length for two points on the same signed meridian. -/
private theorem norm_sub_meridian {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) (r q : ℝ) :
    ‖meridian p u r - meridian p u q‖ = 2 * |sin ((r - q) / 2)| := by
  have hsub : meridian p u r - meridian p u q =
      (cos q - cos r) • p + (sin r - sin q) • u := by
    unfold meridian
    module
  have hsq : ‖meridian p u r - meridian p u q‖ ^ 2 = 2 * (1 - cos (r - q)) := by
    rw [hsub, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hp, hu, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hpu, mul_zero, add_zero, cos_sub]
    nlinarith [sin_sq_add_cos_sq r, sin_sq_add_cos_sq q]
  have hhalf : (2 * |sin ((r - q) / 2)|) ^ 2 = 2 * (1 - cos (r - q)) := by
    rw [Real.abs_sin_half, mul_pow, Real.sq_sqrt (by linarith [cos_le_one (r - q)])]
    ring
  exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp (hsq.trans hhalf.symm)

/-- The chord and absolute radial error have ratio one at the critical radius. -/
private theorem tendsto_chord_div_radial {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) (q : ℝ) :
    Tendsto (fun r => ‖meridian p u r - meridian p u q‖ / |r - q|) (𝓝[≠] q) (𝓝 1) := by
  have hzero : Tendsto (fun r => (r - q) / 2) (𝓝[≠] q) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => (r - q) / 2) :=
      (continuous_id.sub continuous_const).div_const 2
    simpa using (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := {q}ᶜ))
  have hpunctured : Tendsto (fun r => (r - q) / 2) (𝓝[≠] q) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_ne_zero (sub_ne_zero.mpr hr) two_ne_zero
  have h := Real.tendsto_sin_div_nhdsNE_zero.comp hpunctured
  have habs : Tendsto (fun r => |sin ((r - q) / 2) / ((r - q) / 2)|) (𝓝[≠] q) (𝓝 1) := by
    simpa only [Function.comp_def, abs_one] using
      continuous_abs.continuousAt.tendsto.comp h
  refine habs.congr fun r => ?_
  rw [norm_sub_meridian hp hu hpu, abs_div, abs_div, abs_two, div_div_eq_mul_div, mul_comm]

private theorem tendsto_chord_ratio {e b : ℕ → ℝ} {c : ℝ} {d : ℕ}
    (hne : ∀ᶠ n in atTop, e n ≠ 0)
    (hunit : Tendsto (fun n => b n / |e n|) atTop (𝓝 1))
    (hrate : Tendsto (fun n => |e (n + 1)| / |e n| ^ d) atTop (𝓝 c)) :
    Tendsto (fun n => b (n + 1) / b n ^ d) atTop (𝓝 c) := by
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := by
    filter_upwards [hunit.eventually (eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num))]
      with n hn
    exact fun h => hn (by simp [h])
  have hshift := hunit.comp (tendsto_add_atTop_nat 1)
  have h := (hshift.div (hunit.pow d) (by simp)).mul hrate
  simp only [one_pow, div_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hne, (tendsto_add_atTop_nat 1).eventually hne, hb] with n hn hn' hb'
  change (b (n + 1) / |e (n + 1)|) / (b n / |e n|) ^ d *
    (|e (n + 1)| / |e n| ^ d) = b (n + 1) / b n ^ d
  rw [div_pow]
  field_simp [abs_ne_zero.mpr hn, abs_ne_zero.mpr hn', hb']

private theorem orbit_rate {p x : E} (hp : ‖p‖ = 1)
    {η : ℝ} (hη : 2 < η)
    (hlim : Tendsto (fun n : ℕ => radius p ((step p η)^[n] x)) atTop (𝓝 (criticalRadius η)))
    (hunit : ∀ n, ‖(step p η)^[n] x‖ = 1)
    (hiter : ∀ n, radius p ((step p η)^[n] x) = (radialStep η)^[n] (radius p x)) :
    let a := fun n : ℕ => radius p ((step p η)^[n] x)
    let q := criticalRadius η
    (∃ N, (step p η)^[N + 1] x ≠ (step p η)^[N] x ∧
      (step p η)^[N + 2] x = (step p η)^[N] x ∧ ∀ n, a (N + n) = q) ∨
    ((∀ n, a n ≠ q) ∧ Tendsto a atTop (𝓝 q) ∧
      Tendsto (fun n => (a (n + 1) - q) / (a n - q)) atTop (𝓝 (multiplier η)) ∧
      (η = zeroMultiplierStep →
        Tendsto (fun n => (a (n + 1) - q) / (a n - q) ^ 2) atTop
          (𝓝 (-quadraticCoefficient)))) := by
  let a := fun n : ℕ => radius p ((step p η)^[n] x)
  let q := criticalRadius η
  have hsucc (n : ℕ) : a (n + 1) = radialStep η (a n) := by
    change radius p ((step p η)^[n + 1] x) = radialStep η (radius p ((step p η)^[n] x))
    rw [hiter (n + 1), hiter n, Function.iterate_succ_apply']
  by_cases hland : ∃ N, a N = q
  · obtain ⟨N, hN⟩ := hland
    left
    have heq : ∀ n : ℕ, a (N + n) = q := by
      intro n
      induction n with
      | zero => simpa using hN
      | succ n ih => rw [Nat.add_succ, hsucc, ih, radialStep_critical hη]
    have hradius := congrArg cos hN
    have hinner := abs_le.mp (show |⟪p, (step p η)^[N] x⟫_ℝ| ≤ 1 by
      simpa [hp, hunit N] using abs_real_inner_le_norm p ((step p η)^[N] x))
    obtain ⟨hq, hq', _, _⟩ := criticalRadius_trig hη
    have hqπ : criticalRadius η < π := by linarith [pi_pos]
    change cos (arccos (-⟪p, (step p η)^[N] x⟫_ℝ)) = cos (arccos (-criticalHeight η)) at hradius
    rw [cos_arccos (by linarith [hinner.2]) (by linarith [hinner.1]),
      cos_arccos (arccos_lt_pi.mp hqπ).le (arccos_pos.mp hq).le]
      at hradius
    have hcycle := (two_cycle_iff hp (hunit N) (by linarith : 0 < η)).2
      ⟨hη, neg_injective hradius⟩
    exact ⟨N, by simpa only [Function.iterate_succ_apply'] using hcycle.1,
      by simpa only [Function.iterate_succ_apply'] using hcycle.2, heq⟩
  · right
    have hnonlanding (n : ℕ) : a n ≠ q := fun h => hland ⟨n, h⟩
    have hpunctured : Tendsto a atTop (𝓝[≠] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a hlim <|
        Eventually.of_forall hnonlanding
    refine ⟨hnonlanding, hlim, ?_, ?_⟩
    · simpa only [Function.comp_def, ← hsucc] using (tendsto_signed_ratio hη).comp hpunctured
    · rintro rfl
      simpa only [Function.comp_def, ← hsucc] using tendsto_quadratic_ratio.2.comp hpunctured

/-- Transfer the nonlanding radial rates to the chord on each fixed parity. -/
private theorem orbit_parity_rate {p x u : E} (hp : ‖p‖ = 1)
    (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫_ℝ = 0) {η : ℝ} (hη : 2 < η) (k : ℕ) (j : Fin 2)
    (hiter : ∀ n, radius p ((step p η)^[n] x) = (radialStep η)^[n] (radius p x))
    (htail : ∀ n : ℕ, (step p η)^[k + n] x =
      meridian p ((-1 : ℝ) ^ n • u) ((radialStep η)^[k + n] (radius p x)))
    (hne : ∀ n, radius p ((step p η)^[n] x) ≠ criticalRadius η)
    (ha : Tendsto (fun n : ℕ => radius p ((step p η)^[n] x)) atTop (𝓝 (criticalRadius η)))
    (hm : Tendsto (fun n : ℕ =>
      (radius p ((step p η)^[n + 1] x) - criticalRadius η) /
        (radius p ((step p η)^[n] x) - criticalRadius η)) atTop (𝓝 (multiplier η)))
    (hK : η = zeroMultiplierStep → Tendsto (fun n : ℕ =>
      (radius p ((step p η)^[n + 1] x) - criticalRadius η) /
        (radius p ((step p η)^[n] x) - criticalRadius η) ^ 2)
      atTop (𝓝 (-quadraticCoefficient))) :
    let b := fun n : ℕ =>
      ‖(step p η)^[2 * n + (j : ℕ)] x -
        meridian p ((-1 : ℝ) ^ (k + (j : ℕ)) • u) (criticalRadius η)‖
    (η ≠ zeroMultiplierStep →
      0 < multiplier η ^ 2 ∧ multiplier η ^ 2 < 1 ∧
        Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 (multiplier η ^ 2))) ∧
    (η = zeroMultiplierStep →
      0 < quadraticCoefficient ^ 3 ∧
        Tendsto (fun n => b (n + 1) / b n ^ 4) atTop (𝓝 (quadraticCoefficient ^ 3))) := by
  let r := fun n => radius p ((step p η)^[2 * n + (j : ℕ)] x)
  let q := criticalRadius η
  let e := fun n => r n - q
  let v := (-1 : ℝ) ^ (k + (j : ℕ)) • u
  let b := fun n : ℕ => ‖(step p η)^[2 * n + (j : ℕ)] x - meridian p v q‖
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hu]
  have hpv : ⟪p, v⟫_ℝ = 0 := by simp [v, real_inner_smul_right, hpu]
  have hphase : ∀ᶠ n in atTop, (step p η)^[2 * n + (j : ℕ)] x = meridian p v (r n) := by
    filter_upwards [eventually_ge_atTop k] with n hn'
    let i := 2 * n + (j : ℕ)
    have hi : k ≤ i := by dsimp [i]; omega
    have hsign : (-1 : ℝ) ^ (i - k) = (-1) ^ (k + (j : ℕ)) := by
      rw [neg_one_pow_eq_pow_mod_two (i - k), neg_one_pow_eq_pow_mod_two (k + (j : ℕ))]
      congr 1
      dsimp [i]
      omega
    have h := htail (i - k)
    rw [Nat.add_sub_of_le hi, hsign, ← hiter i] at h
    exact h
  have he (n) : e n ≠ 0 := sub_ne_zero.mpr (hne _)
  have hr : Tendsto r atTop (𝓝[≠] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha.comp (tendsto_parity_index j))
      (Eventually.of_forall fun n => hne (2 * n + (j : ℕ)))
  have hb : Tendsto (fun n => b n / |e n|) atTop (𝓝 1) := by
    refine ((tendsto_chord_div_radial hp hv hpv q).comp hr).congr' ?_
    filter_upwards [hphase] with n h
    exact congrArg (fun y => ‖y - meridian p v q‖ / |e n|) h.symm
  have hindex (n : ℕ) : 2 * (n + 1) + (j : ℕ) = 2 * n + (j : ℕ) + 2 := by omega
  obtain ⟨hordinary, hexceptional⟩ :=
    tendsto_radial_parity_rates (e := fun n => radius p ((step p η)^[n] x) - q)
      (j : ℕ) (fun n => sub_ne_zero.mpr (hne n)) hm hK
  constructor
  · intro hη'
    have hmne := mt (multiplier_eq_zero_iff hη).mp hη'
    obtain ⟨hl, hu⟩ := multiplier_bounds hη
    refine ⟨sq_pos_of_ne_zero hmne, ?_, ?_⟩
    · nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + multiplier η by linarith)]
    · simpa only [pow_one] using
        tendsto_chord_ratio (b := b) (e := e) (d := 1) (Eventually.of_forall he) hb
          (by simpa only [e, r, pow_one, hindex] using hordinary hη')
  · intro hη'
    exact ⟨pow_pos tendsto_quadratic_ratio.1 3,
      tendsto_chord_ratio (b := b) (e := e) (Eventually.of_forall he) hb
        (by simpa only [e, r, hindex] using hexceptional hη')⟩

/-- The normalized supercritical orbit away from the south-arrival preimages
either lands on the critical two-cycle or has the stated signed radial and
same-parity norm convergence rates. -/
theorem supercritical_orbit_rate {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) {η : ℝ} (hη : 2 < η) (hbasin : ∀ k, radius p x ≠ arrivalRadius η k) :
    let X := fun n : ℕ => (step p η)^[n] x
    let a := fun n : ℕ => radius p (X n)
    let q := criticalRadius η
    let e := fun n : ℕ => a n - q
    let s := fun t : ℝ => (1 + √(1 + 2 * t ^ 2)) / 2
    let m := fun t : ℝ => s t / (s t - 1) ^ 2 - 1
    let η₀ : ℝ := √(4 + 2 * √5)
    let φ : ℝ := (1 + √5) / 2
    let K := √φ * (1 + 1 / (2 * φ ^ 2))
    (∀ n, a n = (radialStep η)^[n] (radius p x)) ∧
    (-1 < m η ∧ m η < 1) ∧ StrictAntiOn m (Ioi 2) ∧
    2 < η₀ ∧ (m η = 0 ↔ η = η₀) ∧
    ((∃ N, X (N + 1) ≠ X N ∧ X (N + 2) = X N ∧ ∀ n, a (N + n) = q) ∨
     ((∀ n, a n ≠ q) ∧ Tendsto a atTop (𝓝 q) ∧
      Tendsto (fun n => e (n + 1) / e n) atTop (𝓝 (m η)) ∧
      (η = η₀ → 0 < K ∧ Tendsto (fun n => e (n + 1) / e n ^ 2) atTop (𝓝 (-K))) ∧
      ∃ (k : ℕ) (u : E), ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = 0 ∧
        x = meridian p u (radius p x) ∧
        radius p x ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k + 1)) ∧
        ∀ j : Fin 2,
          let v := (-1 : ℝ) ^ (k + (j : ℕ)) • u
          let b := fun n : ℕ => ‖X (2 * n + (j : ℕ)) - meridian p v q‖
          (η ≠ η₀ → 0 < m η ^ 2 ∧ m η ^ 2 < 1 ∧
            Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 (m η ^ 2))) ∧
          (η = η₀ → 0 < K ^ 3 ∧
            Tendsto (fun n => b (n + 1) / b n ^ 4) atTop (𝓝 (K ^ 3))))) := by
  have hiter := radius_iterate hp hx (by linarith : 0 ≤ η)
  refine ⟨hiter, multiplier_bounds hη, multiplier_strictAnti, zeroMultiplierStep_gt_two,
    multiplier_eq_zero_iff hη, ?_⟩
  rcases supercritical_basin hp hx hn hη with ⟨k, hk, _⟩ |
    ⟨k, u, hu, hpu, hmer, hk, _, _, ha, _⟩
  · exact (hbasin k hk).elim
  rcases orbit_rate hp hη ha (orbit_unit hx η) hiter with hcycle | ⟨hne, ha, hm, hK⟩
  · exact Or.inl hcycle
  right
  refine ⟨hne, ha, hm, fun h => ⟨tendsto_quadratic_ratio.1, hK h⟩,
    k, u, hu, hpu, hmer, hk, fun j => ?_⟩
  have htail (n : ℕ) : (step p η)^[k + n] x =
      meridian p ((-1 : ℝ) ^ n • u) ((radialStep η)^[k + n] (radius p x)) :=
    (congrArg ((step p η)^[k + n]) hmer).trans
      (tail_meridian hp hu hpu (by linarith : 1 < η) k n hk)
  exact orbit_parity_rate hp hu hpu hη k j hiter htail hne ha hm hK

end Orbit

end

end D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate
